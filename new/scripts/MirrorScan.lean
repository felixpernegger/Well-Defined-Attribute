import Mathlib
import WellDefined.MirrorScan

/-!
# Scan for `mirror.py`

Run by `new/scripts/mirror.py scan` as `lake env lean new/scripts/MirrorScan.lean`; see
`WellDefined.MirrorScan` for the environment variable and the output.
-/

set_option maxHeartbeats 0

run_meta WellDefined.MirrorScan.scanMain
