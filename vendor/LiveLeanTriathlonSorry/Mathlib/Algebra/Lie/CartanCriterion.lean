/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Janos Wolosz
-/
module

public import Mathlib.Algebra.Lie.Killing
public import LiveLeanTriathlonSorry.Mathlib.Algebra.Lie.HumphreysLemmaGeneral
public import Mathlib.Algebra.Lie.Engel

@[expose] public section

-- WellDefined: the Lie ring of an associative ring is a local instance now, as in
-- `Mathlib.Algebra.Lie.CartanCriterion` (Mathlib v4.35.0-rc2).
attribute [local instance 100] LieRing.ofAssociativeRing

@[expose] public section

open LieAlgebra LieModule LinearMap Module

namespace LieAlgebra

variable (K L : Type*) [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L]

instance IsSemisimple.instIsKilling [IsSemisimple K L] : IsKilling K L where
  killingCompl_top_eq_bot := by
    -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
    sorry

end LieAlgebra
