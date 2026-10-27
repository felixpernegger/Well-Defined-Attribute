import WellDefinedMathlibNew.Core
import WellDefined.MirrorDump

/-!
# Dump for `mirror.py sync --core`

Like `new/scripts/MirrorDump.lean`, but only imports the mirror of core (`WellDefinedMathlibNew.Core`
and the mirrors of `Init` and `Std` modules), so it runs in seconds without Mathlib. See
`WellDefined.MirrorDump` for the environment variables and the output.
-/

set_option pp.unicode.fun true
set_option maxHeartbeats 0

run_meta WellDefined.MirrorDump.dumpMain
