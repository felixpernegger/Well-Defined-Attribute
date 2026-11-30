import Mathlib
import FormalConjecturesForMathlib
import LiveLeanTriathlonSorry
import WellDefinedMathlib
import WellDefined.MirrorUntagged

/-!
# Untagged definitions for `mirror.py untagged`

Run by `scripts/mirror.py untagged` as `lake env lean scripts/MirrorUntagged.lean`; see
`WellDefined.MirrorUntagged` for the environment variables and the output. For core only, without
Mathlib, `mirror.py` runs `scripts/MirrorUntaggedCore.lean` instead.
-/

set_option pp.unicode.fun true
-- The whole report is one command; each definition has its own heartbeats.
set_option maxHeartbeats 0

run_meta WellDefined.MirrorUntagged.untaggedMain
