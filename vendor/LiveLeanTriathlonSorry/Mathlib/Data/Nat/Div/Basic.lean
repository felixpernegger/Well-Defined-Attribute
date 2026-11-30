/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Algebra.GroupWithZero.Nat

@[expose] public section

namespace Nat

-- WellDefined: `dvd_div_of_mul_dvd_left` removed, Mathlib declares it since v4.36.0 (with
-- `b ∣ c / a`; the removed lemma is `Nat.dvd_div_of_mul_dvd_right`, with implicit arguments).
