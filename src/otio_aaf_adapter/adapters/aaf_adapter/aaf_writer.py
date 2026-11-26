# SPDX-License-Identifier: Apache-2.0
# Copyright Contributors to the OpenTimelineIO project

"""AAF Adapter Transcriber

Specifies how to transcribe an OpenTimelineIO file into an AAF file.
"""
from . import hooks

from pathlib import Path
from typing import Tuple
from typing import List
from numbers import Rational
from fractions import Fraction

import aaf2
import aaf2.mobs
import aaf2.mxf
import abc
import datetime
import getpass
import uuid
import opentimelineio as otio
import os
import copy
import re
import logging

from typing import Dict, Any, NamedTuple


AAF_PARAMETERDEF_PAN = aaf2.auid.AUID("e4962322-2267-11d3-8a4c-0050040ef7d2")
AAF_OPERATIONDEF_MONOAUDIOPAN = aaf2.auid.AUID("9d2ea893-0968-11d3-8a38-0050040ef7d2")
AAF_PARAMETERDEF_AVIDPARAMETERBYTEORDER = uuid.UUID(
    "c0038672-a8cf-11d3-a05b-006094eb75cb")
AAF_PARAMETERDEF_AVIDEFFECTID = uuid.UUID(
    "93994bd6-a81d-11d3-a05b-006094eb75cb")
AAF_PARAMETERDEF_AFX_FG_KEY_OPACITY_U = uuid.UUID(
    "8d56813d-847e-11d5-935a-50f857c10000")
AAF_PARAMETERDEF_LEVEL = uuid.UUID("e4962320-2267-11d3-8a4c-0050040ef7d2")
AAF_VVAL_EXTRAPOLATION_ID = uuid.UUID("0e24dd54-66cd-4f1a-b0a0-670ac3a7a0b3")
AAF_OPERATIONDEF_SUBMASTER = uuid.UUID("f1db0f3d-8d64-11d3-80df-006008143e6f")
AAF_OPERATIONDEF_MOTIONCONTROL = uuid.UUID(
    "9d2ea890-0968-11d3-8a38-0050040ef7d2")
AAF_PARAMETERDEF_SPEEDRATIO = uuid.UUID(
    "72559a80-24d7-11d3-8a50-0050040ef7d2")
AAF_PARAMETERDEF_SPEED_MAP_U = uuid.UUID(
    "8d56827c-847e-11d5-935a-50f857c10000")
AAF_PARAMETERDEF_SPEED_OFFSET_MAP_U = uuid.UUID(
    "8d56827d-847e-11d5-935a-50f857c10000")

# The constants Avid writes on every motion effect, as (AUID, name, value).
# 2 is "progressive frame"; a phase and a pulldown of 0 mean neither applies.
# The properties Avid hangs off a PARAM_SPEED_MAP_U control point.
# PP_BASE_FRAME_U is the source frame the effect starts from - 0 forwards, the
# last frame consumed for a reverse - and the four tangents are flat, which is
# what makes an AvidCubicInterpolator curve hold a constant speed.
AAF_PARAMETERDEF_PP_BASE_FRAME_U = uuid.UUID(
    "8d568313-847e-11d5-935a-50f857c10000")
AAF_SPEED_MAP_TANGENTS = (
    (uuid.UUID("8d56830e-847e-11d5-935a-50f857c10000"),
     "PP_IN_TANGENT_POS_U", "Rational", -2),
    (uuid.UUID("8d56830f-847e-11d5-935a-50f857c10000"),
     "PP_IN_TANGENT_VAL_U", "Rational", 0),
    (uuid.UUID("8d568310-847e-11d5-935a-50f857c10000"),
     "PP_OUT_TANGENT_POS_U", "Rational", 2),
    (uuid.UUID("8d568311-847e-11d5-935a-50f857c10000"),
     "PP_OUT_TANGENT_VAL_U", "Rational", 0),
    (uuid.UUID("8d568312-847e-11d5-935a-50f857c10000"),
     "PP_TANGENT_MODE_U", "aafInt32", 1),
)

# The constant parameters Avid writes on its own video transitions, as
# (AUID, name, typedef, value); 18761 is 0x4949, "II", little-endian. Without
# them, and the keyframe tangents, Media Composer takes the effect for an old
# style one and offers to update the sequence. Its dissolve alone also has
# AFX_FIXED_ASPECT_U.
AAF_VIDEO_TRANSITION_FIXED_ASPECT = (
    uuid.UUID("8d56812b-847e-11d5-935a-50f857c10000"),
    "AFX_FIXED_ASPECT_U", "Boolean", True)
AAF_VIDEO_TRANSITION_AVID_PARAMETERS = (
    (uuid.UUID("8d56814d-847e-11d5-935a-50f857c10000"),
     "AFX_FG_KEY2_ENABLED_U", "Boolean", False),
    (uuid.UUID("8d568153-847e-11d5-935a-50f857c10000"),
     "AFX_FG_KEY_SS_ENABLED_U", "Boolean", False),
    (AAF_PARAMETERDEF_AVIDPARAMETERBYTEORDER,
     "AvidParameterByteOrder", "aafUInt16", 18761),
)

# The AvidEffectID Avid writes for each of its video transitions.
AAF_VIDEO_TRANSITION_AVID_EFFECT_IDS = {
    "VideoDissolve_2": "EFF2_BLEND_DISSOLVE",
    "Dip_2": "EFF2_BLEND_DIP",
    "FadeUp_2": "EFF2_BLEND_FADE_UP",
    "FadeDown_2": "EFF2_BLEND_FADE_DOWN",
}

AAF_MOTIONCONTROL_AVID_PARAMETERS = (
    (uuid.UUID("1c5a02d5-e503-4ca6-8617-d7914bb8ac03"),
     "AvidMotionInputFormat", 2),
    (uuid.UUID("8dde1839-6862-4874-a1e9-4fbd1164f22a"),
     "AvidMotionOutputFormat", 2),
    (uuid.UUID("5b22ff71-c51b-11d3-a069-006094eb75cb"),
     "AvidPhase", 0),
    (uuid.UUID("f7ffed29-fc8e-43ed-943a-4b57b5c157ee"),
     "AvidMotionPulldown", 0),
)

# AAF stores a Rational as a pair of int32s.
AAF_RATIONAL_MAX = 0x7FFFFFFF

logger = logging.getLogger(__name__)


class _MarkerColor(NamedTuple):
    """An OTIO marker color translated to both of Avids marker color systems.

    Avid stores two color encodings on every marker: a legacy one limited to 8
    colors (`CommentMarkerColor` / `_ATN_CRM_COLOR`) and a newer extended one with 16
    colors (`CommentMarkerColorExtended` / `_ATN_CRM_COLOR_EXTENDED`). An extended
    color that is not one of the 8 legacy colors falls back to a legacy color
    if required.

    There is five colors (Forest, Denim, Violet, Grey, Gold) exclusive to the Avid
    so we currently do not handle them in the writer translation.
    """
    extended_rgb: Dict[str, int]
    extended_name: str
    legacy_rgb: Dict[str, int]
    legacy_name: str

    @staticmethod
    def _rgb(red: int, green: int, blue: int) -> Dict[str, int]:
        return {"red": red, "green": green, "blue": blue}

    @classmethod
    def for_otio_color(cls, otio_color) -> "_MarkerColor":
        """Return the Avid marker color for an OTIO marker color, defaulting to red.

        `otio_color` is the value of `marker.color`, which is a name string
        in OTIO <= 0.18.1 but an `otio.core.Color` object starting with
        https://github.com/AcademySoftwareFoundation/OpenTimelineIO/pull/2023

        This code is compatible with both color formats.
        """
        rgb = cls._rgb

        def legacy(name, r, g, b):
            # a legacy color is identical in the legacy and extended encoding
            return cls(rgb(r, g, b), name, rgb(r, g, b), name)

        def extended(name, r, g, b, fallback):
            # an extended-only color falls back to a legacy color when legacy
            return cls(rgb(r, g, b), name, fallback.legacy_rgb, fallback.legacy_name)

        red = legacy("Red", 41471, 12134, 6564)
        green = legacy("Green", 13107, 52428, 13107)
        blue = legacy("Blue", 13107, 13107, 52428)
        magenta = legacy("Magenta", 52428, 13107, 52428)

        color_map = {
            "RED": red,
            "GREEN": green,
            "BLUE": blue,
            "CYAN": legacy("Cyan", 13107, 52428, 52428),
            "MAGENTA": magenta,
            "YELLOW": legacy("Yellow", 58981, 58981, 6553),
            "BLACK": legacy("Black", 0, 0, 0),
            "WHITE": legacy("White", 65534, 65535, 65535),
            "PINK": extended("Pink", 61184, 34304, 53504, fallback=magenta),
            "PURPLE": extended("Purple", 23552, 16128, 62720, fallback=blue),
            "ORANGE": extended("Orange", 62464, 33024, 12544, fallback=red),
        }

        if isinstance(otio_color, otio.core.Color):
            # OTIO >0.18: marker.color is a Color object providing a name
            name = otio_color.name or ""
        else:
            # OTIO<=0.18.1: marker.color is already a name string
            name = otio_color or ""
        return color_map.get(name.upper(), red)


def _register_marker_extended_color(aaf_file):
    """Register Avids `CommentMarkerColorExtended` property (no-op if present).

    MC extended (16 color) marker property is not implemented in pyaaf2 yet (as of
    v1.7.1), so we register the property ourselves. The values were extracted from
    examples exported from Media Composer.
    """
    comment_marker = aaf_file.metadict.lookup_classdef("CommentMarker")
    for propdef in comment_marker.all_propertydefs():
        if propdef.name == "CommentMarkerColorExtended":
            return
    comment_marker.register_propertydef(
        "CommentMarkerColorExtended",
        "e96e6d45-c383-11d3-a069-006094eb75cb",
        0xffda,
        "e96e6d43-c383-11d3-a069-006094eb75cb",  # RGBColor record typedef
        False,
        False,
    )


def _is_considered_gap(thing):
    """Returns whether or not thiing can be considered gap.

    TODO: turns generators w/ kind "Slug" inito gap.  Should probably generate
          opaque black instead.
    """
    if isinstance(thing, otio.schema.Gap):
        return True

    if isinstance(thing, otio.schema.Clip) and isinstance(
            thing.media_reference,
            otio.schema.GeneratorReference
    ):
        if thing.media_reference.generator_kind in ("Slug",):
            return True
        else:
            raise otio.exceptions.NotSupportedError(
                "AAF adapter does not support generator references of kind"
                " '{}'".format(thing.media_reference.generator_kind)
            )

    return False


def _nearest_timecode(rate):
    supported_rates = (24.0,
                       25.0,
                       30.0,
                       60.0)
    nearest_rate = 0.0
    min_diff = float("inf")
    for valid_rate in supported_rates:
        if valid_rate == rate:
            return rate

        diff = abs(rate - valid_rate)
        if diff >= min_diff:
            continue

        min_diff = diff
        nearest_rate = valid_rate

    return nearest_rate


def _time_warp(otio_clip):
    """Return the linear time warp on `otio_clip`, or None if it has none.

    `FreezeFrame` subclasses `LinearTimeWarp`, so both work here.
    """
    warp = None
    for effect in otio_clip.effects:
        if not effect.enabled:
            continue
        if warp is None and isinstance(effect, otio.schema.LinearTimeWarp):
            warp = effect
        else:
            logger.warning(
                "Dropping unsupported effect '{}' ({}) on clip '{}'".format(
                    effect.name, type(effect).__name__, otio_clip.name))
    return warp


def _source_length(otio_clip):
    """Return the number of source frames `otio_clip` consumes.

    Includes support for linear speed changes and freeze frames.

    Timeline frame `i` shows source frame `floor(i * speed)`, so the last one
    reached is `floor((length - 1) * speed)` and the count is one more than
    that.
    """
    length = int(otio_clip.visible_range().duration.value)
    warp = _time_warp(otio_clip)
    if warp is None:
        return length
    if warp.time_scalar == 0:
        # A freeze frame holds a single source frame for the whole length.
        return 1
    return max(1, int((length - 1) * abs(warp.time_scalar)) + 1)


def _aaf_rational(value, max_denominator=100000):
    """Return `value` as an AAF Rational.

    Converting a float exactly gives a denominator of 2**52 or so, which both
    reads as noise and overflows once multiplied by a clip length, so round to
    a denominator of Avid's order instead - shrinking it until both halves fit
    the int32s an AAF Rational is made of.
    """
    while max_denominator > 1:
        frac = Fraction(value).limit_denominator(max_denominator)
        if (abs(frac.numerator) <= AAF_RATIONAL_MAX
                and frac.denominator <= AAF_RATIONAL_MAX):
            return aaf2.rational.AAFRational(frac.numerator, frac.denominator)
        max_denominator //= 10
    return aaf2.rational.AAFRational(int(round(value)), 1)


class AAFAdapterError(otio.exceptions.OTIOError):
    pass


class AAFValidationError(AAFAdapterError):
    pass


class AAFFileTranscriber:
    """
    AAFFileTranscriber

    AAFFileTranscriber manages the file-level knowledge during a conversion from
    otio to aaf. This includes keeping track of unique tapemobs and mastermobs.
    """

    def __init__(self, input_otio, aaf_file, embed_essence, create_edgecode,
                 link_media=False, **kwargs):
        """
        AAFFileTranscriber requires an input timeline and an output pyaaf2 file handle.

        Args:
            input_otio(otio.schema.Timeline): an input OpenTimelineIO timeline
            aaf_file(aaf2.file.AAFFile): a pyaaf2 file handle to an output file
            embed_essence(bool): if `True`, media references will be embedded into AAF
            create_edgecode(bool): if `True` each clip will get an EdgeCode slot
                assigned that defines the Avid Frame Count Start / End.
            link_media(bool): if `True`, clips referencing an external OPAtom MXF
                file are linked.
        """
        self.aaf_file = aaf_file

        # enable writing Avids extended marker colors
        _register_marker_extended_color(self.aaf_file)

        self.embed_essence = embed_essence
        self.create_edgecode = create_edgecode
        self.link_media = link_media
        self.compositionmob = self.aaf_file.create.CompositionMob()
        self.compositionmob.name = input_otio.name
        self.compositionmob.usage = "Usage_TopLevel"
        self.aaf_file.content.mobs.append(self.compositionmob)
        self._unique_mastermobs = {}
        self._unique_tapemobs = {}
        self._linked_mastermobs = {}
        self._clip_mob_ids_map = _gather_clip_mob_ids(input_otio,
                                                      link_media=link_media,
                                                      **kwargs)

        # transcribe timeline comments onto composition mob
        self._transcribe_user_comments(input_otio, self.compositionmob)
        self._transcribe_mob_attributes(input_otio, self.compositionmob)

    def _unique_mastermob(self, otio_clip):
        """Get a unique mastermob, identified by clip metadata mob id."""
        mob_id = self._clip_mob_ids_map.get(otio_clip)
        mastermob = self._unique_mastermobs.get(mob_id)
        if not mastermob:
            mastermob = self.aaf_file.create.MasterMob()
            mastermob.name = otio_clip.name
            mastermob.mob_id = aaf2.mobid.MobID(mob_id)
            self.aaf_file.content.mobs.append(mastermob)
            self._unique_mastermobs[mob_id] = mastermob

            # transcribe clip comments / mob attributes onto master mob
            self._transcribe_user_comments(otio_clip, mastermob)
            self._transcribe_mob_attributes(otio_clip, mastermob)

            # transcribe media reference comments / mob attributes onto master mob.
            # this might overwrite clip comments / attributes.
            self._transcribe_user_comments(otio_clip.media_reference, mastermob)
            self._transcribe_mob_attributes(otio_clip.media_reference, mastermob)

        return mastermob

    def _unique_tapemob(self, otio_clip):
        """Get a unique tapemob, identified by clip metadata mob id."""
        mob_id = self._clip_mob_ids_map.get(otio_clip)
        tapemob = self._unique_tapemobs.get(mob_id)
        if not tapemob:
            tapemob = self.aaf_file.create.SourceMob()
            tapemob.name = otio_clip.name
            tapemob.descriptor = self.aaf_file.create.ImportDescriptor()
            # If the edit_rate is not an integer, we need
            # to use drop frame with a nominal integer fps.
            edit_rate = otio_clip.visible_range().duration.rate
            timecode_fps = round(edit_rate)
            tape_slot, tape_timecode_slot = tapemob.create_tape_slots(
                otio_clip.name,
                edit_rate=otio_clip.visible_range().duration.rate,
                timecode_fps=round(otio_clip.visible_range().duration.rate),
                drop_frame=(edit_rate != timecode_fps)
            )
            timecode_start = int(
                otio_clip.media_reference.available_range.start_time.value
            )
            timecode_length = int(
                otio_clip.media_reference.available_range.duration.value
            )

            tape_timecode_slot.segment.start = int(timecode_start)
            tape_timecode_slot.segment.length = int(timecode_length)
            self.aaf_file.content.mobs.append(tapemob)
            self._unique_tapemobs[mob_id] = tapemob

            media = otio_clip.media_reference
            if isinstance(media, otio.schema.ExternalReference) and media.target_url:
                locator = self.aaf_file.create.NetworkLocator()
                locator['URLString'].value = media.target_url
                tapemob.descriptor["Locator"].append(locator)

        return tapemob

    def _link_external_mxf(self, otio_clip, mxf_path, media_kind):
        """Link an external OPAtom MXF, returning a MasterMob and TimelineMobSlot.

        Preserving the material, file and tape package UMIDs, plus essence
        descriptor. The UMIDs are what an editing application matches the media
        against, so this is the difference between an AAF that relinks and one
        that does not.

        Returns:
            Tuple[aaf2.mobs.MasterMob, aaf2.mobslots.TimelineMobSlot]
        """
        cached = self._linked_mastermobs.get(str(mxf_path))
        if cached:
            return cached

        # Raises for anything that is not OPAtom, which is the only operation
        # pattern this can handle.
        linked_mobs = list(self.aaf_file.content.link_external_mxf(str(mxf_path)))

        mastermobs = [mob for mob in linked_mobs
                      if isinstance(mob, aaf2.mobs.MasterMob)]
        if len(mastermobs) != 1:
            raise AAFAdapterError(
                f"Expected exactly one MasterMob from linking "
                f"'{mxf_path}', got {len(mastermobs)}")
        mastermob = mastermobs[0]

        slots = [slot for slot in mastermob.slots
                 if isinstance(slot, aaf2.mobslots.TimelineMobSlot)]
        if not slots:
            raise AAFAdapterError(
                f"No TimelineMobSlot on the MasterMob linked from '{mxf_path}'")

        # OPAtom is one essence stream per file, so there is normally a single
        # slot; prefer one of the track's own media kind if there are more.
        for slot in slots:
            if slot.media_kind == media_kind:
                mastermob_slot = slot
                break
        else:
            mastermob_slot = slots[0]

        if not mastermob.name:
            mastermob.name = otio_clip.name

        self._transcribe_user_comments(otio_clip, mastermob)
        self._transcribe_mob_attributes(otio_clip, mastermob)
        self._transcribe_user_comments(otio_clip.media_reference, mastermob)
        self._transcribe_mob_attributes(otio_clip.media_reference, mastermob)

        self._linked_mastermobs[str(mxf_path)] = (mastermob, mastermob_slot)
        return mastermob, mastermob_slot

    def track_transcriber(self, otio_track):
        """Return an appropriate _TrackTranscriber given an otio track."""
        if otio_track.kind == otio.schema.TrackKind.Video:
            transcriber = VideoTrackTranscriber(self, otio_track,
                                                embed_essence=self.embed_essence,
                                                create_edgecode=self.create_edgecode,
                                                link_media=self.link_media)
        elif otio_track.kind == otio.schema.TrackKind.Audio:
            transcriber = AudioTrackTranscriber(self, otio_track,
                                                embed_essence=self.embed_essence,
                                                create_edgecode=self.create_edgecode,
                                                link_media=self.link_media)
        else:
            raise otio.exceptions.NotSupportedError(
                f"Unsupported track kind: {otio_track.kind}")
        return transcriber

    def add_timecode(self, input_otio, default_edit_rate):
        """
        Add CompositionMob level timecode track base on global_start_time
        if available, otherwise start is set to 0.
        """
        if input_otio.global_start_time:
            edit_rate = input_otio.global_start_time.rate
            start = int(input_otio.global_start_time.value)
        else:
            edit_rate = default_edit_rate
            start = 0

        slot = self.compositionmob.create_timeline_slot(edit_rate)
        slot.name = "TC"

        # indicated that this is the primary timecode track
        slot['PhysicalTrackNumber'].value = 1

        # timecode.start is in edit_rate units NOT timecode fps
        # timecode.fps is only really a hint for a NLE displays on
        # how to display the start frame index to the user.
        # currently only selects basic non drop frame rates
        timecode = self.aaf_file.create.Timecode()
        timecode.fps = int(_nearest_timecode(edit_rate))
        timecode.drop = False
        timecode.start = start
        slot.segment = timecode

    def _transcribe_user_comments(self, otio_item, target_mob):
        """Transcribes user comments on `otio_item` onto `target_mob` in AAF."""

        user_comments = otio_item.metadata.get("AAF", {}).get("UserComments", {})
        for key, val in user_comments.items():
            if isinstance(val, (int, str)):
                target_mob.comments[key] = val
            elif isinstance(val, (float, Rational)):
                target_mob.comments[key] = aaf2.rational.AAFRational(val)
            else:
                logger.warning(
                    f"Skip transcribing unsupported comment value of type "
                    f"'{type(val)}' for key '{key}'."
                )

    def _transcribe_mob_attributes(self, otio_item, target_mob):
        """Transcribes mob attribute list onto the `target_mob`.
        This can be used to roundtrip specific mob config values, like audio channel
        settings.
        """
        mob_attr_map = otio_item.metadata.get("AAF", {}).get("MobAttributeList", {})
        mob_attr_list = aaf2.misc.TaggedValueHelper(target_mob['MobAttributeList'])
        for key, val in mob_attr_map.items():
            if isinstance(val, (int, str)):
                mob_attr_list[key] = val
            elif isinstance(val, (float, Rational)):
                mob_attr_list[key] = aaf2.rational.AAFRational(val)
            else:
                raise ValueError(f"Unsupported mob attribute type '{type(val)}' for "
                                 f"key '{key}'.")


def validate_metadata(timeline):
    """Print a check of necessary metadata requirements for an otio timeline."""

    all_checks = [__check(timeline, "duration().rate")]
    edit_rate = __check(timeline, "duration().rate").value

    for child in timeline.find_children():
        checks = []
        if _is_considered_gap(child):
            checks = [
                __check(child, "duration().rate").equals(edit_rate)
            ]
        if isinstance(child, otio.schema.Clip):
            checks = [
                __check(child, "duration().rate").equals(edit_rate),
                __check(child, "media_reference.available_range.duration.rate"
                        ).equals(edit_rate),
                __check(child, "media_reference.available_range.start_time.rate"
                        ).equals(edit_rate)
            ]
        if isinstance(child, otio.schema.Transition):
            checks = [
                __check(child, "duration().rate").equals(edit_rate),
                __check(child, "metadata['AAF']['PointList']"),
                __check(child, "metadata['AAF']['OperationGroup']['Operation']"
                               "['DataDefinition']['Name']"),
                __check(child, "metadata['AAF']['OperationGroup']['Operation']"
                               "['Description']"),
                __check(child, "metadata['AAF']['OperationGroup']['Operation']"
                               "['Name']"),
                __check(child, "metadata['AAF']['CutPoint']")
            ]
        all_checks.extend(checks)

    if any(check.errors for check in all_checks):
        raise AAFValidationError("\n" + "\n".join(
            sum([check.errors for check in all_checks], [])))


def _mxf_path_for_clip(otio_clip):
    """Return the resolved path of a clip's external MXF media, or `None`.

    `None` means this clip is not something MXF linking can handle - it has no
    media reference, references something other than a file, references a file
    that is not an existing `.mxf`, or references an MXF whose operation
    pattern is not OPAtom. None of those are errors; the clip falls through to
    the synthesised mob chain it would have had without linking at all.
    """
    media_ref = otio_clip.media_reference
    if not isinstance(media_ref, otio.schema.ExternalReference):
        return None
    if media_ref.is_missing_reference or not media_ref.target_url:
        return None

    try:
        path = Path(otio.url_utils.filepath_from_url(media_ref.target_url))
    except ValueError:
        return None

    if path.suffix.lower() != ".mxf" or not path.is_file():
        return None

    # `link_external_mxf` reads OPAtom only, and raises for the rest. Checking
    # here instead means an OP1a camera original is simply not linked, rather
    # than failing an export that would otherwise have succeeded.
    try:
        operation_pattern = aaf2.mxf.MXFFile(str(path)).operation_pattern
    except Exception as e:
        # `aaf2.mxf` raises bare `Exception`s, so this cannot be narrower.
        logger.warning(f"Not linking '{path}', which could not be read as an "
                       f"MXF: {e}")
        return None

    if operation_pattern != "OPAtom":
        logger.warning(f"Not linking '{path}': its operation pattern is "
                       f"{operation_pattern or 'unrecognised'}, and only "
                       f"OPAtom can be linked.")
        return None

    return path


def _gather_clip_mob_ids(input_otio,
                         prefer_file_mob_id=False,
                         use_empty_mob_ids=False,
                         link_media=False,
                         **kwargs):
    """
    Create dictionary of otio clips with their corresponding mob ids.
    """

    def _from_clip_metadata(clip):
        """Get the MobID from the clip.metadata."""
        return (clip.metadata.get("AAF", {}).get("MobID") or
                clip.metadata.get("AAF", {}).get("SourceID"))

    def _from_media_reference_metadata(clip):
        """Get the MobID from the media_reference.metadata."""
        return (clip.media_reference.metadata.get("AAF", {}).get("MobID") or
                clip.media_reference.metadata.get("AAF", {}).get("SourceID"))

    def _from_mxf_file(clip):
        """Get the MobID from the material package of a referenced MXF file.

        This is the id `link_external_mxf` will give the MasterMob, so the
        mob ids map agrees with the mobs linking actually creates.
        """
        path = _mxf_path_for_clip(clip)
        if path is None:
            return None
        material_packages = list(aaf2.mxf.MXFFile(str(path)).material_packages())
        if len(material_packages) != 1:
            return None
        return material_packages[0].mob_id

    def _from_aaf_file(clip):
        """ Get the MobID from the AAF file itself."""
        mob_id = None
        if isinstance(clip.media_reference, otio.schema.ExternalReference):
            target_url = clip.media_reference.target_url
            if os.path.isfile(target_url) and target_url.endswith("aaf"):
                with aaf2.open(clip.media_reference.target_url) as aaf_file:
                    mastermobs = list(aaf_file.content.mastermobs())
                    if len(mastermobs) == 1:
                        mob_id = mastermobs[0].mob_id
        return mob_id

    def _generate_empty_mobid(clip):
        """Generate a meaningless MobID."""
        return aaf2.mobid.MobID.new()

    strategies = [
        _from_clip_metadata,
        _from_media_reference_metadata,
        _from_aaf_file
    ]

    if link_media:
        strategies.insert(strategies.index(_from_aaf_file), _from_mxf_file)

    if prefer_file_mob_id:
        strategies.remove(_from_aaf_file)
        strategies.insert(0, _from_aaf_file)

    if use_empty_mob_ids:
        strategies.append(_generate_empty_mobid)

    clip_mob_ids = {}

    for otio_clip in input_otio.find_clips():
        if _is_considered_gap(otio_clip):
            continue
        for strategy in strategies:
            mob_id = strategy(otio_clip)
            if mob_id:
                clip_mob_ids[otio_clip] = mob_id
                break
        else:
            raise AAFAdapterError(f"Cannot find mob ID for clip {otio_clip}")

    return clip_mob_ids


def _stackify_nested_groups(timeline):
    """
    Ensure that all nesting in a given timeline is in a stack container.
    This conforms with how AAF thinks about nesting, there needs
    to be an outer container, even if it's just one object.
    """
    copied = copy.deepcopy(timeline)
    for track in copied.tracks:
        for i, child in enumerate(track.find_children()):
            is_nested = isinstance(child, otio.schema.Track)
            is_parent_in_stack = isinstance(child.parent(), otio.schema.Stack)
            if is_nested and not is_parent_in_stack:
                stack = otio.schema.Stack()
                track.remove(child)
                stack.append(child)
                track.insert(i, stack)
    return copied


class _TrackTranscriber:
    """
    _TrackTranscriber is the base class for the conversion of a given otio track.

    _TrackTranscriber is not meant to be used by itself. It provides the common
    functionality to inherit from. We need an abstract base class because Audio and
    Video are handled differently.
    """
    __metaclass__ = abc.ABCMeta

    def __init__(self, root_file_transcriber, otio_track,
                 embed_essence, create_edgecode, link_media=False):
        """
        _TrackTranscriber

        Args:
            root_file_transcriber(AAFFileTranscriber): the corresponding 'parent'
                AAFFileTranscriber object
            otio_track(otio.schema.Track): the given otio_track to convert
            embed_essence(bool): if `True`, referenced media files in clips will be
                embedded into the AAF file
            create_edgecode(bool): if `True` each clip will get an EdgeCode slot
                assigned that defines the Avid Frame Count Start / End.
            link_media(bool): if `True`, clips referencing an external OPAtom MXF
                file are linked to it rather than given a synthesised mob chain.
        """
        self.root_file_transcriber = root_file_transcriber
        self.compositionmob = root_file_transcriber.compositionmob
        self.aaf_file = root_file_transcriber.aaf_file
        self.otio_track = otio_track
        self.edit_rate = self.otio_track.find_children()[0].duration().rate
        self.embed_essence = embed_essence
        self.create_edgecode = create_edgecode
        self.link_media = link_media
        self.timeline_mobslot, self.sequence = self._create_timeline_mobslot()
        self.timeline_mobslot.name = self.otio_track.name
        self.timeline_mobslot[
            'PhysicalTrackNumber'
        ].value = self._aaf_physical_track_number

    @property
    def _aaf_physical_track_number(self) -> int:
        """The 1-based index of this track among the tracks of the same kind.

        Markers re-attach on read via (DescribedSlots[0], PhysicalTrackNumber), so
        the marker EventMobSlot and the picture slot it annotates must share this.
        """
        same_kind = [
            track for track in self.otio_track.parent()
            if track.kind == self.otio_track.kind
        ]
        return same_kind.index(self.otio_track) + 1

    def transcribe(self, otio_child):
        """Transcribe otio child to corresponding AAF object"""
        if _is_considered_gap(otio_child):
            filler = self.aaf_filler(otio_child)
            return filler
        elif isinstance(otio_child, otio.schema.Transition):
            transition = self.aaf_transition(otio_child)
            return transition
        elif isinstance(otio_child, otio.schema.Clip):
            source_clip = self.aaf_sourceclip(otio_child)
            warp = _time_warp(otio_child)
            if warp is not None:
                return self.aaf_motion_control(otio_child, source_clip, warp)
            return source_clip
        elif isinstance(otio_child, otio.schema.Track):
            sequence = self.aaf_sequence(otio_child)
            return sequence
        elif isinstance(otio_child, otio.schema.Stack):
            operation_group = self.aaf_operation_group(otio_child)
            return operation_group
        else:
            raise otio.exceptions.NotSupportedError(
                f"Unsupported otio child type: {type(otio_child)}")

    @property
    @abc.abstractmethod
    def media_kind(self) -> str:
        """Return the string for what kind of track this is."""
        pass

    @property
    @abc.abstractmethod
    def _master_mob_slot_id(self) -> int:
        """
        Return the MasterMob Slot ID for the corresponding track media kind
        """
        # MasterMob's and MasterMob slots have to be unique. We handle unique
        # MasterMob's with _unique_mastermob(). We also need to protect against
        # duplicate MasterMob slots. As of now, we mandate all picture clips to
        # be created in MasterMob slot 1 and all sound clips to be created in
        # MasterMob slot 2. While this is a little inadequate, it works for now
        pass

    @abc.abstractmethod
    def _create_timeline_mobslot(self) \
            -> Tuple[aaf2.mobslots.TimelineMobSlot, aaf2.components.Sequence]:
        """
        Return a timeline_mobslot and sequence for this track.

        In AAF, a TimelineMobSlot is a container for the Sequence. A Sequence is
        analogous to an otio track.

        Returns:
            Returns a tuple of (TimelineMobSlot, Sequence)
        """
        pass

    @abc.abstractmethod
    def default_descriptor(self, otio_clip) -> aaf2.essence.EssenceDescriptor:
        pass

    @abc.abstractmethod
    def _transition_point_properties(self, op_def_name, length, span):
        """Return the ControlPointPointProperties for one transition keyframe,
        `span` being the time between the two keyframes as a fraction of the
        transition's `length` - none by default.
        """
        return None

    def _transition_avid_parameters(self, op_def_name):
        """Return any extra parameters for a transition's OperationGroup -
        none by default.
        """
        return []

    def _transition_parameters(self) -> \
            Tuple[List[aaf2.dictionary.ParameterDef], aaf2.misc.Parameter]:
        pass

    @abc.abstractmethod
    def _import_essence_for_clip(self,
                                 otio_clip: otio.schema.Clip,
                                 essence_path: Path) \
            -> Tuple[aaf2.mobs.MasterMob, aaf2.mobslots.TimelineMobSlot]:
        pass

    def aaf_network_locator(self, otio_external_ref):
        locator = self.aaf_file.create.NetworkLocator()
        locator['URLString'].value = otio_external_ref.target_url
        return locator

    def _copy_essence_for_clip(self,
                               otio_clip: otio.schema.Clip,
                               aaf_file_path: Path) \
            -> Tuple[aaf2.mobs.MasterMob, aaf2.mobslots.TimelineMobSlot]:
        # get Mob ID and make make sure it's a valid MobID object type
        mob_id = self.root_file_transcriber._clip_mob_ids_map.get(otio_clip)
        if isinstance(mob_id, str):
            urn_str = mob_id
            mob_id = aaf2.mobs.MobID()
            mob_id.urn = urn_str

        # open source AAF file and copy essence
        with aaf2.open(str(aaf_file_path), "r") as src_aaf:
            # copy over master mob and essence from source AAF to target AAF
            for src_master_mob in src_aaf.content.mastermobs():
                if src_master_mob.mob_id != mob_id:
                    continue

                # copy the essence data from file src_aaf to target aaf
                for i, slot in enumerate(src_master_mob.slots):
                    if isinstance(
                            slot, aaf2.mobslots.TimelineMobSlot
                    ):
                        # copy essence from file aaf_file_path to target aaf
                        src_source_mob = slot.segment.mob
                        essence_data_copy = src_source_mob.essence.copy(
                            root=self.aaf_file
                        )
                        self.aaf_file.content.essencedata.append(essence_data_copy)

                        # copy source mob from file aaf_file_path to target aaf
                        src_source_mob = slot.segment.mob
                        source_mob_copy = src_source_mob.copy(root=self.aaf_file)
                        self.aaf_file.content.mobs.append(source_mob_copy)
                        break
                else:
                    raise AAFAdapterError(
                        f"No essence data to copy for MasterMob with "
                        f"ID '{mob_id}' in media reference AAF file: {aaf_file_path}"
                    )

                # copy master mob from file aaf_file_path to target aaf
                master_mob_copy = src_master_mob.copy(root=self.aaf_file)
                self.aaf_file.content.mobs.append(master_mob_copy)

                # get timeline slot for master mob
                for slot in master_mob_copy.slots:
                    if isinstance(
                            slot, aaf2.mobslots.TimelineMobSlot
                    ):
                        master_mob_copy_tl_slot = slot
                        break
                else:
                    raise AAFAdapterError(f"No TimelineMobSlot for MasterMob "
                                          f"with ID '{mob_id}'.")

                break
            else:
                raise AAFAdapterError(f"No matching MasterMob with ID '{mob_id}' "
                                      f"in media reference AAF file: {aaf_file_path}")

            return master_mob_copy, master_mob_copy_tl_slot

    def aaf_filler(self, otio_gap):
        """Convert an otio Gap into an aaf Filler"""
        length = int(otio_gap.visible_range().duration.value)
        filler = self.aaf_file.create.Filler(self.media_kind, length)
        return filler

    def aaf_sourceclip(self, otio_clip):
        """Convert an OTIO Clip into a pyaaf SourceClip.
        If `self.embed_essence` is `True`, we attempt to import / embed
        the media reference target URL file into the new AAF as media essence.
        Otherwise, if `self.link_media` is `True` and the clip references an
        existing OPAtom MXF file, the mob chain is linked from that MXF rather
        than synthesised.

        Args:
            otio_clip(otio.schema.Clip): input OTIO clip

        Returns:
            `aaf2.components.SourceClip`

        """
        mxf_path = _mxf_path_for_clip(otio_clip) if self.link_media else None

        if self.embed_essence and not otio_clip.media_reference.is_missing_reference:
            # embed essence for clip media
            target_path = Path(
                otio.url_utils.filepath_from_url(otio_clip.media_reference.target_url)
            )
            if not target_path.is_file():
                raise FileNotFoundError(f"Cannot find file to embed essence from: "
                                        f"'{target_path}'")

            if target_path.suffix == ".aaf":
                # copy over mobs and essence from existing AAF file
                mastermob, mastermob_slot = self._copy_essence_for_clip(
                    otio_clip, target_path
                )
            elif target_path.suffix in (".dnx", ".wav"):
                # import essence from clip media reference
                mastermob, mastermob_slot = self._import_essence_for_clip(
                    otio_clip=otio_clip, essence_path=target_path
                )
            else:
                raise AAFAdapterError(
                    f"Cannot embed media reference at: '{target_path}'."
                    f"Only .aaf / .dnx / .wav files are supported."
                    f"You can add logic to transcode your media for "
                    f"embedding by implementing a "
                    f"'{hooks.HOOK_PRE_WRITE_TRANSCRIBE}' hook.")
        elif mxf_path is not None:
            mastermob, mastermob_slot = \
                self.root_file_transcriber._link_external_mxf(
                    otio_clip=otio_clip,
                    mxf_path=mxf_path,
                    media_kind=self.media_kind,
                )
        else:
            # Anything `link_media` cannot link - a missing reference, a
            # generator, a non-MXF file - still gets the synthesised chain, so
            # mixed timelines export as they always did.
            tapemob, tapemob_slot = self._create_tapemob(otio_clip)
            filemob, filemob_slot = self._create_filemob(otio_clip, tapemob,
                                                         tapemob_slot)
            mastermob, mastermob_slot = self._create_mastermob(otio_clip,
                                                               filemob,
                                                               filemob_slot)

        # We need both `start_time` and `duration`
        # Here `start` is the offset between `first` and `in` values.

        offset = (otio_clip.visible_range().start_time -
                  otio_clip.available_range().start_time)
        start = int(offset.value)
        # A SourceClip counts source frames, which a time warp makes differ
        # from the length the clip occupies on the timeline. The timeline
        # length goes on the OperationGroup `transcribe()` wraps this in.
        length = _source_length(otio_clip)

        # ...and that is how a speed change can ask for source frames that do
        # not exist. Avid accepts such a file and shows the effect, then
        # throws "target sample is entirely past EOF" the moment it plays it,
        # so say so here rather than leaving it to be found in Avid.
        available = int(otio_clip.available_range().duration.value)
        if start + length > available:
            warp = _time_warp(otio_clip)
            because = ""
            if warp is not None:
                because = " (a speed of {} over {} timeline frames)".format(
                    warp.time_scalar,
                    int(otio_clip.visible_range().duration.value))
            logger.warning(
                "Clip '%s' needs source frames %d-%d%s, but only %d are "
                "available - %d past the end. The AAF will import but not "
                "play.",
                otio_clip.name, start, start + length - 1, because, available,
                start + length - available)

        compmob_clip = self.compositionmob.create_source_clip(
            slot_id=self.timeline_mobslot.slot_id,
            # XXX: Python3 requires these to be passed as explicit ints
            start=int(start),
            length=int(length),
            media_kind=self.media_kind
        )
        compmob_clip.mob = mastermob
        compmob_clip.slot = mastermob_slot
        compmob_clip.slot_id = mastermob_slot.slot_id

        # convert OTIO color to uint 16bit and store in source clip attributes
        if otio_clip.color is not None:
            red_val, green_val, blue_val, _ = otio_clip.color.to_rgba_int_list(16)
            mob_attr_list = aaf2.misc.TaggedValueHelper(
                compmob_clip['ComponentAttributeList']
            )
            mob_attr_list["_COLOR_R"] = red_val
            mob_attr_list["_COLOR_G"] = green_val
            mob_attr_list["_COLOR_B"] = blue_val

        # create edgecode for Avid Frame Count properties
        if self.create_edgecode:
            ec_tl_slot = self._create_edgecode_timeline_slot(
                edit_rate=self.edit_rate,
                start=int(otio_clip.available_range().start_time.value),
                length=int(otio_clip.available_range().duration.value)
            )
            mastermob.slots.append(ec_tl_slot)

        # check if we need to set mark-in / mark-out
        if otio_clip.visible_range() != otio_clip.available_range():
            mastermob_slot["MarkIn"].value = int(
                otio_clip.visible_range().start_time.value
            )
            mastermob_slot["MarkOut"].value = int(
                otio_clip.visible_range().start_time.value
            ) + length

        return compmob_clip

    def aaf_motion_control(self, otio_clip, aaf_segment, warp):
        """Wrap `aaf_segment` in a "Motion Control" OperationGroup carrying
        `warp`.

        Avid expresses a speed change as a time-warp OperationGroup whose
        length is the timeline length, holding a SourceClip whose length is
        the source frames consumed. SpeedRatio is the ratio between the two,
        negative for a reverse - which is the whole of how a reverse is
        expressed, the SourceClip range staying ascending.

        SpeedRatio alone cannot carry the speed: being a ratio of whole frame
        counts it quantises to steps of 1/length, so 598 timeline frames at
        1.04167 become 598/623 and read back as 1.04181. Avid writes the exact
        speed beside it in PARAM_SPEED_MAP_U and PARAM_SPEED_OFFSET_MAP_U,
        whose Rationals are not tied to frame counts - in Avid's own files
        SpeedRatio disagrees with them outright (8/15 where the speed is 2).
        The reader prefers the offset map, so writing these makes the round
        trip exact.
        """
        datadef = self.aaf_file.dictionary.lookup_datadef(self.media_kind)

        op_def = self.aaf_file.create.OperationDef(
            AAF_OPERATIONDEF_MOTIONCONTROL, "Motion Control")
        self.aaf_file.dictionary.register_def(op_def)
        op_def.media_kind = self.media_kind
        op_def["IsTimeWarp"].value = True
        op_def["Bypass"].value = 0
        op_def["NumberInputs"].value = 1
        op_def["OperationCategory"].value = "OperationCategory_Effect"
        op_def["DataDefinition"].value = datadef

        param_def = self.aaf_file.create.ParameterDef(
            AAF_PARAMETERDEF_SPEEDRATIO,
            "SpeedRatio",
            "",
            self.aaf_file.dictionary.lookup_typedef("Rational"))
        self.aaf_file.dictionary.register_def(param_def)

        avid_param_defs = []
        for param_auid, param_name, _ in AAF_MOTIONCONTROL_AVID_PARAMETERS:
            avid_param_def = self.aaf_file.create.ParameterDef(
                param_auid,
                param_name,
                "",
                self.aaf_file.dictionary.lookup_typedef("aafInt32"))
            self.aaf_file.dictionary.register_def(avid_param_def)
            avid_param_defs.append(avid_param_def)

        # Avid declares these five on the OperationDef - notably not the two
        # speed maps, which it writes on the OperationGroup regardless.
        op_def["ParametersDefined"].extend([param_def] + avid_param_defs)

        length = int(otio_clip.visible_range().duration.value)
        speed_ratio = Fraction(length, aaf_segment.length)
        if warp.time_scalar < 0:
            speed_ratio = -speed_ratio

        operation_group = self.aaf_file.create.OperationGroup(op_def, length)
        operation_group.media_kind = self.media_kind
        operation_group["DataDefinition"].value = datadef
        operation_group.parameters.append(
            self.aaf_file.create.ConstantValue(
                param_def,
                aaf2.rational.AAFRational(speed_ratio.numerator,
                                          speed_ratio.denominator)))

        # Constants describing the field handling the speed is computed in.
        # The reader ignores all four; they are here because Avid writes them
        # on every motion effect of its own.
        for avid_param_def, (_, _, value) in zip(
                avid_param_defs, AAF_MOTIONCONTROL_AVID_PARAMETERS):
            operation_group.parameters.append(
                self.aaf_file.create.ConstantValue(avid_param_def, value))

        scalar = warp.time_scalar

        # The source frame the effect starts from: 0 forwards, and the last
        # frame consumed for a reverse, which is how Avid expresses one - the
        # SourceClip range stays ascending and counts down from here.
        first_frame = aaf_segment.length - 1 if scalar < 0 else 0

        # Avid marks every control point on a *speed* RelativeFixed, whose
        # times are absolute frames, and reserves Proportional for the
        # normalised times it writes on a freeze frame. We were writing
        # absolute times tagged Proportional, so Avid rescaled them and the
        # effect - a reverse included - came out playing forwards.
        edit_hint = "Proportional" if scalar == 0 else "RelativeFixed"

        # The speed itself, as a single control point - what Avid's own UI
        # shows.
        operation_group.parameters.append(
            self.aaf_varying_value(
                AAF_PARAMETERDEF_SPEED_MAP_U, "PARAM_SPEED_MAP_U",
                aaf2.misc.CubicInterpolator, "AvidCubicInterpolator",
                [(0, scalar)],
                edit_hint=edit_hint,
                point_properties=self.aaf_speed_map_point_properties(
                    first_frame)))

        # The offset map gives the source frame reached at each timeline
        # frame, so its slope is the speed. A reverse counts down from the
        # last source frame consumed, which is how Avid writes one and why the
        # SourceClip range can stay ascending.
        operation_group.parameters.append(
            self.aaf_varying_value(
                AAF_PARAMETERDEF_SPEED_OFFSET_MAP_U, "PARAM_SPEED_OFFSET_MAP_U",
                aaf2.misc.LinearInterp, "LinearInterp",
                [(0, first_frame),
                 (length, first_frame + length * scalar)],
                edit_hint=edit_hint))

        # Avid writes this on every motion effect of its own; we left it off.
        operation_group["OpGroupMotionCtlOffsetMapAdjust"].value = (
            aaf2.rational.AAFRational(0, 1))

        operation_group.segments.append(aaf_segment)
        return operation_group

    def aaf_speed_map_point_properties(self, base_frame):
        """Return the ControlPointPointProperties Avid puts on a speed-map
        control point: the base frame, and flat tangents for a constant speed.
        """
        properties = [(AAF_PARAMETERDEF_PP_BASE_FRAME_U, "PP_BASE_FRAME_U",
                       "Rational", base_frame)]
        properties.extend(AAF_SPEED_MAP_TANGENTS)
        return self.aaf_constant_values(properties)

    def aaf_constant_values(self, properties):
        """Return a ConstantValue for each (AUID, name, typedef, value) in
        `properties`, registering its ParameterDef.
        """
        values = []
        for param_auid, param_name, typedef, value in properties:
            param_def = self.aaf_file.create.ParameterDef(
                param_auid,
                param_name,
                "",
                self.aaf_file.dictionary.lookup_typedef(typedef))
            self.aaf_file.dictionary.register_def(param_def)
            if typedef == "Rational":
                value = _aaf_rational(value)
            values.append(self.aaf_file.create.ConstantValue(param_def, value))

        return values

    def aaf_varying_value(self, param_auid, param_name, interpolation_auid,
                          interpolation_name, points, edit_hint="Proportional",
                          point_properties=None):
        """Return a VaryingValue parameter holding `points`, a list of
        (time, value) pairs written as AAF Rationals.

        `edit_hint` says how the point times are to be read: Proportional for
        times normalised over the effect, RelativeFixed for absolute frames.
        `point_properties`, if given, is hung off the first control point.
        """
        param_def = self.aaf_file.create.ParameterDef(
            param_auid,
            param_name,
            "",
            self.aaf_file.dictionary.lookup_typedef("Rational"))
        self.aaf_file.dictionary.register_def(param_def)

        interpolation_def = self.aaf_file.create.InterpolationDef(
            interpolation_auid, interpolation_name, interpolation_name)
        self.aaf_file.dictionary.register_def(interpolation_def)

        varying_value = self.aaf_file.create.VaryingValue()
        varying_value.parameterdef = param_def
        varying_value["Interpolation"].value = interpolation_def
        varying_value["VVal_Extrapolation"].value = AAF_VVAL_EXTRAPOLATION_ID
        varying_value["VVal_FieldCount"].value = 1

        for index, (time, value) in enumerate(points):
            point = self.aaf_file.create.ControlPoint()
            point["EditHint"].value = edit_hint
            point["Time"].value = _aaf_rational(time)
            point["Value"].value = _aaf_rational(value)
            if point_properties and index == 0:
                point["ControlPointPointProperties"].extend(point_properties)
            varying_value["PointList"].append(point)

        return varying_value

    def aaf_transition(self, otio_transition):
        """Convert an otio Transition into an aaf Transition"""
        if (otio_transition.transition_type !=
                otio.schema.TransitionTypes.SMPTE_Dissolve):
            print(
                "Unsupported transition type: {}".format(
                    otio_transition.transition_type))
            return None

        transition_params, varying_value = self._transition_parameters()

        interpolation_def = self.aaf_file.create.InterpolationDef(
            aaf2.misc.LinearInterp, "LinearInterp", "Linear keyframe interpolation")
        self.aaf_file.dictionary.register_def(interpolation_def)
        varying_value["Interpolation"].value = (
            self.aaf_file.dictionary.lookup_interperlationdef("LinearInterp"))

        pointlist = otio_transition.metadata["AAF"]["PointList"]

        c1 = self.aaf_file.create.ControlPoint()
        c1["EditHint"].value = "Proportional"
        c1.value = pointlist[0]["Value"]
        c1.time = pointlist[0]["Time"]

        c2 = self.aaf_file.create.ControlPoint()
        c2["EditHint"].value = "Proportional"
        c2.value = pointlist[1]["Value"]
        c2.time = pointlist[1]["Time"]

        op_def_name = otio_transition.metadata["AAF"][
            "OperationGroup"
        ]["Operation"]["Name"]

        # Each keyframe gets its own copy of any properties, they can't be
        # shared between control points
        length = int(otio_transition.duration().value)
        for point in (c1, c2):
            point_properties = self._transition_point_properties(
                op_def_name, length,
                float(pointlist[1]["Time"]) - float(pointlist[0]["Time"]))
            if point_properties:
                point["ControlPointPointProperties"].extend(point_properties)

        varying_value["PointList"].extend([c1, c2])

        op_group_metadata = otio_transition.metadata["AAF"]["OperationGroup"]
        effect_id = op_group_metadata["Operation"].get("Identification")
        is_time_warp = op_group_metadata["Operation"].get("IsTimeWarp")
        by_pass = op_group_metadata["Operation"].get("Bypass")
        number_inputs = op_group_metadata["Operation"].get("NumberInputs")
        operation_category = op_group_metadata["Operation"].get("OperationCategory")
        data_def = self.aaf_file.dictionary.lookup_datadef(str(self.media_kind))

        description = op_group_metadata["Operation"]["Description"]

        # Create OperationDefinition
        op_def = self.aaf_file.create.OperationDef(uuid.UUID(effect_id), op_def_name)
        self.aaf_file.dictionary.register_def(op_def)
        op_def.media_kind = self.media_kind
        datadef = self.aaf_file.dictionary.lookup_datadef(self.media_kind)
        op_def["IsTimeWarp"].value = is_time_warp
        op_def["Bypass"].value = by_pass
        op_def["NumberInputs"].value = number_inputs
        op_def["OperationCategory"].value = str(operation_category)
        op_def["ParametersDefined"].extend(transition_params)
        op_def["DataDefinition"].value = data_def
        op_def["Description"].value = str(description)

        # Create OperationGroup
        operation_group = self.aaf_file.create.OperationGroup(op_def, length)
        operation_group["DataDefinition"].value = datadef
        operation_group["Parameters"].append(varying_value)
        operation_group["Parameters"].extend(
            self._transition_avid_parameters(op_def_name))

        # Create Transition
        transition = self.aaf_file.create.Transition(self.media_kind, length)
        transition["OperationGroup"].value = operation_group
        transition["CutPoint"].value = otio_transition.metadata["AAF"]["CutPoint"]
        transition["DataDefinition"].value = datadef
        return transition

    def aaf_sequence(self, otio_track):
        """Convert an otio Track into an aaf Sequence"""
        sequence = self.aaf_file.create.Sequence(media_kind=self.media_kind)
        sequence.components.value = []
        length = 0
        for nested_otio_child in otio_track:
            result = self.transcribe(nested_otio_child)
            length += result.length
            sequence.components.append(result)
        sequence.length = length
        return sequence

    def _transcribe_marker(self,
                           otio_marker: otio.schema.Marker,
                           otio_marker_parent: otio.core.Item
                           ) -> aaf2.components.DescriptiveMarker:
        marker_metadata = otio_marker.metadata.get("AAF", {})
        prev_attrs = marker_metadata.get("CommentMarkerAttributeList", {})
        prev_comments = marker_metadata.get("UserComments", {})

        # NOTE: Avid misspelled the user property as "CommentMarkerUSer",
        # which is the key the reader produces, so we keep that typo.
        username = (
            marker_metadata.get("CommentMarkerUSer")
            or prev_attrs.get("_ATN_CRM_USER")
            or getpass.getuser()
        )

        # grab marker color from OTIO marker object
        marker_color = _MarkerColor.for_otio_color(otio_marker.color)

        # MC reads the marker date from the Int32 unix timestamps below, NOT
        # from the CommentMarkerTime / CommentMarkerDate strings. We set the strings
        # anyway for legibility (and other tools may read them?). Preserve all of them
        # on round-trip, falling back to "now" for new markers.
        time_now = datetime.datetime.now()
        create_date = int(
            prev_attrs.get("_ATN_CRM_LONG_CREATE_DATE") or time_now.timestamp()
        )
        mod_date = int(prev_attrs.get("_ATN_CRM_LONG_MOD_DATE") or create_date)
        date_str = (
            marker_metadata.get("CommentMarkerDate")
            or prev_attrs.get("_ATN_CRM_DATE")
            or time_now.strftime("%m/%d/%Y")
        )
        time_str = (
            marker_metadata.get("CommentMarkerTime")
            or prev_attrs.get("_ATN_CRM_TIME")
            or time_now.strftime("%H:%M")
        )

        range_in_track = otio_marker_parent.transformed_time_range(
            otio_marker.marked_range, self.otio_track
        )

        aaf_marker = self.aaf_file.create.DescriptiveMarker()

        # A marker in MC is a point event and seemingly does not care about Length.
        # However, pyaaf2 (1.7.0) currently initializes the Length property to 0.
        # The OTIO AAF reader reads that value to determine the marker length
        # (defaults to 1), so we want to set the marker length anyway,
        # to enable proper round trips.
        aaf_marker['Length'].value = int(otio_marker.marked_range.duration.value)

        # DescribedSlots points at the picture slot this marker annotates.
        # Media Composer only reads the first entry, and the marker is re-attached
        # on read via (DescribedSlots[0], EventMobSlot.PhysicalTrackNumber), so this
        # must be the timeline slot id of the track being transcribed.
        aaf_marker['DescribedSlots'].value = {int(self.timeline_mobslot.slot_id)}
        aaf_marker['Position'].value = int(range_in_track.start_time.value)

        comment = otio_marker.comment or otio_marker.name

        aaf_marker['Comment'].value = comment
        aaf_marker['CommentMarkerUser'].value = username
        aaf_marker['CommentMarkerColor'].value = marker_color.legacy_rgb
        aaf_marker['CommentMarkerColorExtended'].value = marker_color.extended_rgb
        aaf_marker['CommentMarkerTime'].value = time_str
        aaf_marker['CommentMarkerDate'].value = date_str

        # Mirror everything we can into the marker attribute list.
        # MC displays some of these values only in the Marker window.
        attr_list = aaf2.misc.TaggedValueHelper(
            aaf_marker['CommentMarkerAttributeList']
        )
        attr_list["_ATN_CRM_COM"] = comment
        attr_list["_ATN_CRM_USER"] = username
        attr_list["_ATN_CRM_DATE"] = date_str
        attr_list["_ATN_CRM_TIME"] = time_str
        attr_list["_ATN_CRM_COLOR"] = marker_color.legacy_name
        attr_list["_ATN_CRM_COLOR_EXTENDED"] = marker_color.extended_name
        attr_list["_ATN_CRM_MARKNAME"] = otio_marker.name
        attr_list["_ATN_CRM_LONG_CREATE_DATE"] = create_date
        attr_list["_ATN_CRM_LONG_MOD_DATE"] = mod_date

        # UserComments mirror what Avid round-trips for the marker UI. DatabaseID /
        # _ATN_CRM_ID is an MC internal IDs, we dont create them if they are not there.
        database_id = prev_comments.get("DatabaseID") or prev_attrs.get("_ATN_CRM_ID")
        if database_id:
            attr_list["_ATN_CRM_ID"] = database_id
        user_comments = aaf2.misc.TaggedValueHelper(aaf_marker['UserComments'])
        user_comments["Comment"] = comment
        if database_id:
            user_comments["DatabaseID"] = database_id

        return aaf_marker

    def transcribe_aaf_descriptive_markers(self):
        """Transcribe all OTIO markers on the track onto one EventMobSlot which we
        append to the composition mob.
        """
        # collect all OTIO marker parents on the track
        otio_markers_parents = {}
        for otio_marker in self.otio_track.markers:
            otio_markers_parents[otio_marker] = self.otio_track

        for track_child in self.otio_track.find_children():
            child_markers = getattr(track_child, "markers", [])
            for child_marker in child_markers:
                otio_markers_parents[child_marker] = track_child

        if not otio_markers_parents:
            return

        # Create a mob to hold the markers. MC needs one EventMobSlot per marked track,
        # so we start with a high SlotID (1000+) that doesn't collide with the
        # other slots on the composition mob.
        event_mob_slot = self.aaf_file.create.EventMobSlot()
        event_mob_slot['EditRate'].value = self.edit_rate

        existing_slot_ids = {slot.slot_id for slot in self.compositionmob.slots}
        event_slot_id = 1000
        while event_slot_id in existing_slot_ids:
            event_slot_id += 1
        event_mob_slot['SlotID'].value = event_slot_id

        # attaches the markers to the right track
        event_mob_slot[
            'PhysicalTrackNumber'
        ].value = self._aaf_physical_track_number

        # create a sequence with all markers for the track
        sequence = self.aaf_file.create.Sequence("DescriptiveMetadata")
        markers = [
            self._transcribe_marker(otio_marker, marker_parent)
            for otio_marker, marker_parent in otio_markers_parents.items()
        ]

        # Markers on an EventMobSlot should be sorted by increasing position.
        for marker in sorted(markers, key=lambda m: m['Position'].value):
            sequence.components.append(marker)

        event_mob_slot.segment = sequence
        self.compositionmob.slots.append(event_mob_slot)

    def aaf_operation_group(self, otio_stack):
        """
        Create and return an OperationGroup which will contain other AAF objects
        to support OTIO nesting
        """
        # Create OperationDefinition
        op_def = self.aaf_file.create.OperationDef(AAF_OPERATIONDEF_SUBMASTER,
                                                   "Submaster")
        self.aaf_file.dictionary.register_def(op_def)
        op_def.media_kind = self.media_kind
        datadef = self.aaf_file.dictionary.lookup_datadef(self.media_kind)

        # These values are necessary for pyaaf2 OperationDefinitions
        op_def["IsTimeWarp"].value = False
        op_def["Bypass"].value = 0
        op_def["NumberInputs"].value = -1
        op_def["OperationCategory"].value = "OperationCategory_Effect"
        op_def["DataDefinition"].value = datadef

        # Create OperationGroup
        operation_group = self.aaf_file.create.OperationGroup(op_def)
        operation_group.media_kind = self.media_kind
        operation_group["DataDefinition"].value = datadef

        length = 0
        for nested_otio_child in otio_stack:
            result = self.transcribe(nested_otio_child)
            length += result.length
            operation_group.segments.append(result)
        operation_group.length = length
        return operation_group

    def _create_tapemob(self, otio_clip):
        """
        Return a physical sourcemob for an otio Clip based on the MobID.

        Returns:
            Returns a tuple of (TapeMob, TapeMobSlot)
        """
        tapemob = self.root_file_transcriber._unique_tapemob(otio_clip)
        tapemob_slot = tapemob.create_empty_slot(self.edit_rate, self.media_kind)
        tapemob_slot.segment.length = int(
            otio_clip.media_reference.available_range.duration.value)
        tapemob_slot.segment.start = int(
            otio_clip.media_reference.available_range.start_time.value)
        return tapemob, tapemob_slot

    def transcribe_otio_aaf_descriptor(
        self,
        descriptor: aaf2.essence.FileDescriptor,
        otio_aaf_descriptor: Dict[str, Any],
    ) -> aaf2.essence.FileDescriptor:
        """
        Transcribe the properties of AAF descriptor if the are not yet mapped.

        Args:
            descriptor (_type_): AAF descriptor to be transcribed.
            otio_aaf_descriptor (_type_): OTIO representation of the descriptor.

        Returns:
            descriptor: The default-transcribed AAF descriptor extended with
            the properties from otio_aaf_descriptor.
        """
        for key, value in otio_aaf_descriptor.items():
            # ClassName is not an AAF property
            if key == "ClassName":
                continue

            # Don't overwrite already set properties
            if key in descriptor:
                continue

            try:
                key_typedef = descriptor[key].typedef
                key_native_type = self.aaf_file.metadict.lookup_class(
                    key_typedef.class_id
                )

                if (
                    key_native_type is aaf2.types.TypeDefRecord
                    and key_typedef.type_name == "AUID"
                ):
                    key_native_value = aaf2.types.AUID(value)
                    descriptor[key].value = key_native_value
                else:
                    descriptor[key].value = value
            except KeyError as e:
                logger.warning(f'Translation of "{key}" is impossible: {e}')

        return descriptor

    def _create_filemob(self, otio_clip, tapemob, tapemob_slot):
        """
        Return a file sourcemob for an otio Clip. Needs a tapemob and tapemob slot.

        Returns:
            Returns a tuple of (FileMob, FileMobSlot)
        """
        filemob = self.aaf_file.create.SourceMob()
        self.aaf_file.content.mobs.append(filemob)

        filemob.descriptor = self.default_descriptor(otio_clip)
        filemob_slot = filemob.create_timeline_slot(self.edit_rate)
        filemob_clip = filemob.create_source_clip(
            slot_id=filemob_slot.slot_id,
            length=tapemob_slot.segment.length,
            media_kind=tapemob_slot.segment.media_kind)
        filemob_clip.mob = tapemob
        filemob_clip.slot = tapemob_slot
        filemob_clip.slot_id = tapemob_slot.slot_id
        filemob_slot.segment = filemob_clip
        return filemob, filemob_slot

    def _create_mastermob(self, otio_clip, filemob, filemob_slot):
        """
        Return a mastermob for an otio Clip. Needs a filemob and filemob slot.

        Returns:
            Returns a tuple of (MasterMob, MasterMobSlot)
        """
        mastermob = self.root_file_transcriber._unique_mastermob(otio_clip)
        timecode_length = int(otio_clip.media_reference.available_range.duration.value)

        try:
            mastermob_slot = mastermob.slot_at(self._master_mob_slot_id)
        except IndexError:
            mastermob_slot = (
                mastermob.create_timeline_slot(edit_rate=self.edit_rate,
                                               slot_id=self._master_mob_slot_id))
        mastermob_clip = mastermob.create_source_clip(
            slot_id=mastermob_slot.slot_id,
            length=timecode_length,
            media_kind=self.media_kind)
        mastermob_clip.mob = filemob
        mastermob_clip.slot = filemob_slot
        mastermob_clip.slot_id = filemob_slot.slot_id
        mastermob_slot.segment = mastermob_clip
        return mastermob, mastermob_slot

    def _create_edgecode_timeline_slot(self, edit_rate, start, length):
        """Creates and edgecode timeline mob slot, which is needed
        to set Frame Count Start and Frame Count End values in Avid.

        Args:
            aaf_file(aaf2.AAFFile): AAF file handle
            edit_rate(Fraction): fractional edit rate
            start(int): Frame Count Start frame number
            length(int): clip length

        Returns:
            aaf2.TimelineMobSlot: edgecode TL mob slot

        """
        edgecode = self.aaf_file.create.EdgeCode()
        edgecode.media_kind = "Edgecode"
        edgecode["Start"].value = start
        edgecode["Length"].value = length
        edgecode["AvEdgeType"].value = 3
        edgecode["AvFilmType"].value = 0
        edgecode["FilmKind"].value = "Ft35MM"
        edgecode["CodeFormat"].value = "EtNull"

        ec_tl_slot = self.aaf_file.create.TimelineMobSlot(slot_id=20,
                                                          edit_rate=edit_rate)
        ec_tl_slot.name = "EC1"
        ec_tl_slot.segment = edgecode

        # Important magic number from Avid,
        # track number has to be 6 otherwise MC will ignore it
        ec_tl_slot["PhysicalTrackNumber"].value = 6

        return ec_tl_slot


class VideoTrackTranscriber(_TrackTranscriber):
    """Video track kind specialization of TrackTranscriber."""

    @property
    def media_kind(self):
        return "picture"

    @property
    def _master_mob_slot_id(self):
        return 1

    def _create_timeline_mobslot(self):
        """
        Create a Sequence container (TimelineMobSlot) and Sequence.

        TimelineMobSlot --> Sequence
        """
        timeline_mobslot = self.compositionmob.create_timeline_slot(
            edit_rate=self.edit_rate)
        sequence = self.aaf_file.create.Sequence(media_kind=self.media_kind)
        sequence.components.value = []
        timeline_mobslot.segment = sequence
        return timeline_mobslot, sequence

    def default_descriptor(self, otio_clip):
        descriptor_dict = otio_clip.media_reference.metadata.get("AAF", {}).get(
            "EssenceDescription", {})

        descriptor_class = descriptor_dict.get("ClassName")
        if descriptor_class:
            descriptor = getattr(self.aaf_file.create, descriptor_class)()
        else:
            descriptor = self.aaf_file.create.CDCIDescriptor()
            descriptor_class = "CDCIDescriptor"

        video_linemap = descriptor_dict.get("VideoLineMap", [42, 0])
        video_linemap = [int(x) for x in video_linemap]

        if isinstance(descriptor, aaf2.essence.CDCIDescriptor):
            descriptor["ComponentWidth"].value = int(
                descriptor_dict.get("ComponentWidth", 8)
            )
            descriptor["HorizontalSubsampling"].value = int(
                descriptor_dict.get("HorizontalSubsampling", 2)
            )
        elif isinstance(descriptor, aaf2.essence.RGBADescriptor):
            # This is a hack for aaf2's inability of dealing with
            # empty pixel layout list that OTIO has
            default_pixel_layout = [
                {'Code': 'CompRed', 'Size': 8},
                {'Code': 'CompGreen', 'Size': 8},
                {'Code': 'CompBlue', 'Size': 8}
            ]
            pixel_layout = descriptor_dict.get("PixelLayout", default_pixel_layout)
            if (len(pixel_layout) == 0):
                pixel_layout = default_pixel_layout

            descriptor["PixelLayout"].value = pixel_layout

        descriptor["ImageAspectRatio"].value = descriptor_dict.get(
            "ImageAspectRatio", "16/9"
        )
        descriptor["StoredWidth"].value = int(
            descriptor_dict.get("StoredWidth", 1920)
        )
        descriptor["StoredHeight"].value = int(
            descriptor_dict.get("StoredHeight", 1080)
        )
        descriptor["FrameLayout"].value = descriptor_dict.get(
            "FrameLayout", "FullFrame"
        )
        descriptor["VideoLineMap"].value = video_linemap

        # aaf2 Rational follows python's fractions logic,
        # thus able to construct from anything
        descriptor["SampleRate"].value = str(aaf2.rational.AAFRational(
            descriptor_dict.get("SampleRate", 24)))
        descriptor["Length"].value = int(descriptor_dict.get("Length", 1))

        media = otio_clip.media_reference
        if isinstance(media, otio.schema.ExternalReference):
            if media.target_url:
                locator = self.aaf_network_locator(media)
                descriptor["Locator"].append(locator)
            if media.available_range:
                descriptor['SampleRate'].value = media.available_range.duration.rate
                descriptor["Length"].value = int(media.available_range.duration.value)

        # Finalize the descriptor with the rest of the properties
        descriptor = self.transcribe_otio_aaf_descriptor(descriptor, descriptor_dict)

        return descriptor

    def _transition_point_properties(self, op_def_name, length, span):
        """Return the tangents Avid puts on each keyframe of its own video
        transitions: flat, and 0.4 of the frames between the two keyframes
        long, the times being proportional over length - 1 frames.
        """
        if op_def_name not in AAF_VIDEO_TRANSITION_AVID_EFFECT_IDS:
            return None
        tangent = 0.4 * span * (length - 1)
        return self.aaf_constant_values([
            (param_auid, param_name, typedef,
             -tangent if param_name == "PP_IN_TANGENT_POS_U" else
             tangent if param_name == "PP_OUT_TANGENT_POS_U" else value)
            for param_auid, param_name, typedef, value in AAF_SPEED_MAP_TANGENTS
        ])

    def _transition_avid_parameters(self, op_def_name):
        """Return the constant parameters Avid writes on its own video
        transition `op_def_name`, or none if it isn't one of Avid's.
        """
        effect_id = AAF_VIDEO_TRANSITION_AVID_EFFECT_IDS.get(op_def_name)
        if effect_id is None:
            return []
        parameters = list(AAF_VIDEO_TRANSITION_AVID_PARAMETERS)
        if op_def_name == "VideoDissolve_2":
            parameters.insert(0, AAF_VIDEO_TRANSITION_FIXED_ASPECT)
        values = self.aaf_constant_values(parameters)
        values.append(self.aaf_file.create.ConstantValue(
            self.aaf_file.dictionary.lookup_parameterdef("AvidEffectID"),
            bytearray(effect_id.encode("ascii") + b"\0")))
        return values

    def _transition_parameters(self):
        """
        Return video transition parameters
        """
        # Create ParameterDef for AvidParameterByteOrder
        byteorder_typedef = self.aaf_file.dictionary.lookup_typedef("aafUInt16")
        param_byteorder = self.aaf_file.create.ParameterDef(
            AAF_PARAMETERDEF_AVIDPARAMETERBYTEORDER,
            "AvidParameterByteOrder",
            "",
            byteorder_typedef)
        self.aaf_file.dictionary.register_def(param_byteorder)

        # Create ParameterDef for AvidEffectID
        avid_effect_typdef = self.aaf_file.dictionary.lookup_typedef("AvidBagOfBits")
        param_effect_id = self.aaf_file.create.ParameterDef(
            AAF_PARAMETERDEF_AVIDEFFECTID,
            "AvidEffectID",
            "",
            avid_effect_typdef)
        self.aaf_file.dictionary.register_def(param_effect_id)

        # Create ParameterDef for AFX_FG_KEY_OPACITY_U
        opacity_param_def = self.aaf_file.dictionary.lookup_typedef("Rational")
        opacity_param = self.aaf_file.create.ParameterDef(
            AAF_PARAMETERDEF_AFX_FG_KEY_OPACITY_U,
            "AFX_FG_KEY_OPACITY_U",
            "",
            opacity_param_def)
        self.aaf_file.dictionary.register_def(opacity_param)

        # Create VaryingValue
        opacity_u = self.aaf_file.create.VaryingValue()
        opacity_u.parameterdef = self.aaf_file.dictionary.lookup_parameterdef(
            "AFX_FG_KEY_OPACITY_U")
        opacity_u["VVal_Extrapolation"].value = AAF_VVAL_EXTRAPOLATION_ID
        opacity_u["VVal_FieldCount"].value = 1

        return [param_byteorder, param_effect_id], opacity_u

    def _import_essence_for_clip(self, otio_clip, essence_path):
        """Implements DNX video essence import"""
        available_range = otio_clip.media_reference.available_range
        start = int(available_range.start_time.value)
        length = int(available_range.duration.value)
        edit_rate = round(available_range.duration.rate)

        # create master mobs
        mastermob = self.root_file_transcriber._unique_mastermob(otio_clip)
        tape_mob = self.root_file_transcriber._unique_tapemob(otio_clip)
        tape_clip = tape_mob.create_source_clip(self._master_mob_slot_id, start=start)

        # import video essence
        mastermob_slot = mastermob.import_dnxhd_essence(path=str(essence_path),
                                                        edit_rate=edit_rate,
                                                        tape=tape_clip,
                                                        length=length,
                                                        offline=False)
        return mastermob, mastermob_slot


class AudioTrackTranscriber(_TrackTranscriber):
    """Audio track kind specialization of TrackTranscriber."""

    @property
    def media_kind(self):
        return "sound"

    @property
    def _master_mob_slot_id(self):
        return 2

    def aaf_sourceclip(self, otio_clip):
        # Parameter Definition
        typedef = self.aaf_file.dictionary.lookup_typedef("Rational")
        param_def = self.aaf_file.create.ParameterDef(AAF_PARAMETERDEF_PAN,
                                                      "Pan",
                                                      "Pan",
                                                      typedef)
        self.aaf_file.dictionary.register_def(param_def)
        interp_def = self.aaf_file.create.InterpolationDef(aaf2.misc.LinearInterp,
                                                           "LinearInterp",
                                                           "LinearInterp")
        self.aaf_file.dictionary.register_def(interp_def)

        # generate PointList for pan
        varying_value = self.aaf_file.create.VaryingValue()
        varying_value.parameterdef = param_def
        varying_value["Interpolation"].value = interp_def

        length = int(otio_clip.duration().value)

        # default pan points are mid pan
        default_points = [
            {
                "ControlPointSource": 2,
                "Time": f"0/{length}",
                "Value": "1/2",
            },
            {
                "ControlPointSource": 2,
                "Time": f"{length - 1}/{length}",
                "Value": "1/2",
            }
        ]
        cp_dict_list = otio_clip.metadata.get("AAF", {}).get("Pan", {}).get(
            "ControlPoints", default_points)

        for cp_dict in cp_dict_list:
            point = self.aaf_file.create.ControlPoint()
            point["Time"].value = aaf2.rational.AAFRational(cp_dict["Time"])
            point["Value"].value = aaf2.rational.AAFRational(cp_dict["Value"])
            point["ControlPointSource"].value = cp_dict["ControlPointSource"]
            varying_value["PointList"].append(point)

        opgroup = self.timeline_mobslot.segment
        opgroup.parameters.append(varying_value)

        return super().aaf_sourceclip(otio_clip)

    def _create_timeline_mobslot(self):
        """
        Create a Sequence container (TimelineMobSlot) and Sequence.
        Sequence needs to be in an OperationGroup.

        TimelineMobSlot --> OperationGroup --> Sequence
        """
        # TimelineMobSlot
        timeline_mobslot = self.compositionmob.create_sound_slot(
            edit_rate=self.edit_rate)
        # OperationDefinition
        opdef = self.aaf_file.create.OperationDef(AAF_OPERATIONDEF_MONOAUDIOPAN,
                                                  "Audio Pan")
        opdef.media_kind = self.media_kind
        opdef["NumberInputs"].value = 1
        self.aaf_file.dictionary.register_def(opdef)
        # OperationGroup
        total_length = int(sum([t.duration().value for t in self.otio_track]))
        opgroup = self.aaf_file.create.OperationGroup(opdef)
        opgroup.media_kind = self.media_kind
        opgroup.length = total_length
        timeline_mobslot.segment = opgroup
        # Sequence
        sequence = self.aaf_file.create.Sequence(media_kind=self.media_kind)
        sequence.components.value = []
        sequence.length = total_length
        opgroup.segments.append(sequence)
        return timeline_mobslot, sequence

    def default_descriptor(self, otio_clip):
        descriptor = self.aaf_file.create.PCMDescriptor()
        descriptor_dict = otio_clip.media_reference.metadata.get("AAF", {}).get(
            "EssenceDescription", {})

        sample_rate = float(aaf2.rational.AAFRational(
            descriptor_dict.get("SampleRate", 48000)))
        descriptor_dict["AverageBPS"] = int(descriptor_dict.get("AverageBPS", 96000))
        descriptor_dict["BlockAlign"] = int(descriptor_dict.get("BlockAlign", 2))
        descriptor_dict["QuantizationBits"] = int(
            descriptor_dict.get("QuantizationBits", 16)
        )

        if isinstance(otio_clip.media_reference, otio.schema.ExternalReference):
            locator = self.aaf_network_locator(otio_clip.media_reference)
            descriptor["Locator"].append(locator)

        descriptor_dict["AudioSamplingRate"] = float(aaf2.rational.AAFRational(
            descriptor_dict.get("AudioSamplingRate", 48000))
        )
        descriptor_dict["Channels"] = int(descriptor_dict.get("Channels", 1))
        descriptor_dict["SampleRate"] = sample_rate
        descriptor_dict["Length"] = int(descriptor_dict.get("Length", int(
            otio_clip.media_reference.available_range.duration.rescaled_to(
                sample_rate).value
        )))

        # Finalize the descriptor with the rest of the properties
        descriptor = self.transcribe_otio_aaf_descriptor(descriptor, descriptor_dict)

        return descriptor

    def _transition_parameters(self):
        """
        Return audio transition parameters
        """
        # Create ParameterDef for ParameterDef_Level
        def_level_typedef = self.aaf_file.dictionary.lookup_typedef("Rational")
        param_def_level = self.aaf_file.create.ParameterDef(AAF_PARAMETERDEF_LEVEL,
                                                            "ParameterDef_Level",
                                                            "",
                                                            def_level_typedef)
        self.aaf_file.dictionary.register_def(param_def_level)

        # Create VaryingValue
        level = self.aaf_file.create.VaryingValue()
        level.parameterdef = (
            self.aaf_file.dictionary.lookup_parameterdef("ParameterDef_Level"))

        return [param_def_level], level


class __check:
    """
    __check is a private helper class that safely gets values given to check
    for existence and equality
    """

    def __init__(self, obj, tokenpath):
        self.orig = obj
        self.value = obj
        self.errors = []
        self.tokenpath = tokenpath
        try:
            for token in re.split(r"[\.\[]", tokenpath):
                if token.endswith("()"):
                    self.value = getattr(self.value, token.replace("()", ""))()
                elif "]" in token:
                    self.value = self.value[token.strip("[]'\"")]
                else:
                    self.value = getattr(self.value, token)
        except Exception as e:
            self.value = None
            self.errors.append("{}{} {}.{} does not exist, {}".format(
                self.orig.name if hasattr(self.orig, "name") else "",
                type(self.orig),
                type(self.orig).__name__,
                self.tokenpath, e))

    def equals(self, val):
        """Check if the retrieved value is equal to a given value."""
        if self.value is not None and self.value != val:
            self.errors.append(
                "{}{} {}.{} not equal to {} (expected) != {} (actual)".format(
                    self.orig.name if hasattr(self.orig, "name") else "",
                    type(self.orig),
                    type(self.orig).__name__, self.tokenpath, val, self.value))
        return self
