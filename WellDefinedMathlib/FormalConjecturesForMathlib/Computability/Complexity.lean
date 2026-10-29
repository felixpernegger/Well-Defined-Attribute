module

public import FormalConjecturesForMathlib.Computability.Complexity
import all FormalConjecturesForMathlib.Computability.Complexity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Computability.Complexity`

Mirror of `FormalConjecturesForMathlib.Computability.Complexity` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Computability.Complexity`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev ComplexityTheory.DecisionProblem : Type
--|   The type of decision problems.
--|
--|   We define these as functions from lists of booleans to booleans, implicitly assuming the usual
--|   encodings.
-- total

--| abbrev ComplexityTheory.DecisionComplexityClass : Type
--|   The type of complexity classes. We define these as sets of decision problems.
-- total

--| def ComplexityTheory.IsPolyTimeWithEncoding {α β Γα Γβ : Type}
--|    (ea : Computability.Encoding α Γα) (eb : Computability.Encoding β Γβ) (f : α → β) :
--|    Prop
--|   `IsPolyTimeWithEncoding ea eb f` asserts that `f` is computable in polynomial time when its
--|   input and output are encoded via the given `Encoding`s `ea` and `eb`.
-- total

--| def ComplexityTheory.IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
--|    (f : α → β) : Prop
--|   A function is polynomial-time computable when it is `IsPolyTimeWithEncoding` for the canonical
--|   `Bool`-alphabet encodings of its domain and codomain as given by the `BitstringEncoding`
--|   typeclass.
-- total

--| def ComplexityTheory.P : ComplexityTheory.DecisionComplexityClass
--|   The class P is the set of decision problems decidable in polynomial time by a deterministic
--|   Turing machine.
-- total

--| def ComplexityTheory.NP : ComplexityTheory.DecisionComplexityClass
--|   The class NP is the set of decision problems such that there exists a polynomial `p` over ℕ
--|   and a poly-time Turing machine where for all `x`, `L x = true` iff there exists a `w` of
--|   length at most `p (|x|)` such that the Turing machine accepts the pair `(x,w)`.
--|
--|   See Definition 2.1 in Arora-Barak (2009).
-- total

--| def ComplexityTheory.coNP : ComplexityTheory.DecisionComplexityClass
--|   The class coNP is the set of decision problems whose complements are in NP.
-- total

/-! ## Tags of operations not declared in this module -/
