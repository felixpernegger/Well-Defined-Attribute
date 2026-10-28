/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import LiveLeanTriathlonSorry.Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/MittagLeffler.lean` by
-- `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `MittagLeffler`

Mirrored from `LiveLeanTriathlonSorry/MittagLeffler/All.lean` by `Archive/scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

open CategoryTheory Limits Functor

universe u v

variable {I : Type u} [Preorder I] (F : Iᵒᵖ ⥤ Type v) [hI : Countable I] [IsDirected I (· ≤ ·)]

set_option backward.isDefEq.respectTransparency false in
open ShortComplex Opposite in
@[stacks 0598, AMS 18]
theorem IsMittagLeffler.mapShortExact (S : ShortComplex (Iᵒᵖ ⥤ Ab)) (hS : S.ShortExact)
    (hA : (S.X₁ ⋙ forget Ab).IsMittagLeffler) : (S.map lim).ShortExact := by sorry

#well_defined_obligations IsMittagLeffler.mapShortExact
attribute [well_defined] IsMittagLeffler.mapShortExact
