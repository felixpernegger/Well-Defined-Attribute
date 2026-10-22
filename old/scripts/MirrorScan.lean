import Mathlib
import WellDefinedOld.MirrorScan

/-!
# Scan for `mirror.py`

Run by `old/scripts/mirror.py scan` as `lake env lean old/scripts/MirrorScan.lean`; see
`WellDefinedOld.MirrorScan` for the environment variable and the output.
-/

set_option maxHeartbeats 0

run_meta WellDefined.MirrorScan.scanMain
