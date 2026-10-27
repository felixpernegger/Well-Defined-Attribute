import Mathlib
import FormalConjecturesForMathlib
import LiveLeanTriathlonSorry
import WellDefinedMathlibNew
import WellDefined.MirrorDump

/-!
# Dump for `mirror.py`

Run by `new/scripts/mirror.py` as `lake env lean new/scripts/MirrorDump.lean`; see
`WellDefined.MirrorDump` for the environment variables and the output. For the mirror of core
only, without Mathlib, `mirror.py` runs `new/scripts/MirrorDumpCore.lean` instead.
-/

set_option pp.unicode.fun true
-- The whole dump is one command, so its heartbeats grow with the mirror.
set_option maxHeartbeats 0

run_meta WellDefined.MirrorDump.dumpMain
