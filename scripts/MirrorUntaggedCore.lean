import WellDefinedMathlib.Core
import WellDefined.MirrorUntagged

/-!
# Untagged definitions for `mirror.py untagged --core`

Like `scripts/MirrorUntagged.lean`, but only imports the mirror of core (`WellDefinedMathlib.Core`
and the mirrors of `Init` and `Std` modules), so it runs without Mathlib. See
`WellDefined.MirrorUntagged` for the environment variables and the output.
-/

set_option pp.unicode.fun true
set_option maxHeartbeats 0

run_meta WellDefined.MirrorUntagged.untaggedMain
