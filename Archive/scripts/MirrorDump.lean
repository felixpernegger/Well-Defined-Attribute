import Mathlib
import FormalConjecturesForMathlib
import LiveLeanTriathlonSorry
import WellDefinedOldMathlib
import WellDefinedOld.MirrorDump

/-!
# Dump for `mirror.py`

Run by `Archive/scripts/mirror.py` as `lake env lean Archive/scripts/MirrorDump.lean`; see
`WellDefinedOld.MirrorDump` for the environment variables and the output. For the mirror of core
only, without Mathlib, `mirror.py` runs `Archive/scripts/MirrorDumpCore.lean` instead.
-/

set_option pp.unicode.fun true
-- The whole dump is one command, so its heartbeats grow with the mirror.
set_option maxHeartbeats 0

run_meta WellDefined.MirrorDump.dumpMain
