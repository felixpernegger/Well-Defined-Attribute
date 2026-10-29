module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
import all Mathlib.ModelTheory.Algebra.Ring.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.ModelTheory.Basic

/-!
# Well-definedness tags for `Mathlib.ModelTheory.Algebra.Ring.Basic`

Mirror of `Mathlib.ModelTheory.Algebra.Ring.Basic` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.ModelTheory.Algebra.Ring.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def FirstOrder.instDecidableEqRingFunc.decEq {a✝ : ℕ} (x✝ x✝¹ : FirstOrder.ringFunc a✝) :
--|    Decidable (x✝ = x✝¹)
-- total

--| def FirstOrder.Language.ring : FirstOrder.Language
--|   The language of rings contains the operations `(+,*,-,0,1)`
-- total

--| abbrev FirstOrder.Ring.addFunc : FirstOrder.Language.ring.Functions 2
--|   `RingFunc.add`, but with the defeq type `Language.ring.Functions 2` instead of `RingFunc 2`
-- total

--| abbrev FirstOrder.Ring.mulFunc : FirstOrder.Language.ring.Functions 2
--|   `RingFunc.mul`, but with the defeq type `Language.ring.Functions 2` instead of `RingFunc 2`
-- total

--| abbrev FirstOrder.Ring.negFunc : FirstOrder.Language.ring.Functions 1
--|   `RingFunc.neg`, but with the defeq type `Language.ring.Functions 1` instead of `RingFunc 1`
-- total

--| abbrev FirstOrder.Ring.zeroFunc : FirstOrder.Language.ring.Functions 0
--|   `RingFunc.zero`, but with the defeq type `Language.ring.Functions 0` instead of `RingFunc 0`
-- total

--| abbrev FirstOrder.Ring.oneFunc : FirstOrder.Language.ring.Functions 0
--|   `RingFunc.one`, but with the defeq type `Language.ring.Functions 0` instead of `RingFunc 0`
-- total

--| instance FirstOrder.Ring.instZeroTermRing.{u_2} (α : Type u_2) :
--|    Zero (FirstOrder.Language.ring.Term α)

--| instance FirstOrder.Ring.instOneTermRing.{u_2} (α : Type u_2) :
--|    One (FirstOrder.Language.ring.Term α)

--| instance FirstOrder.Ring.instAddTermRing.{u_2} (α : Type u_2) :
--|    Add (FirstOrder.Language.ring.Term α)

--| instance FirstOrder.Ring.instMulTermRing.{u_2} (α : Type u_2) :
--|    Mul (FirstOrder.Language.ring.Term α)

--| instance FirstOrder.Ring.instNegTermRing.{u_2} (α : Type u_2) :
--|    Neg (FirstOrder.Language.ring.Term α)

--| instance FirstOrder.Ring.instFintypeSymbolsRing : Fintype FirstOrder.Language.ring.Symbols

--| def FirstOrder.Ring.compatibleRingOfRing.{u_2} (R : Type u_2) [Add R] [Mul R] [Neg R]
--|    [One R] [Zero R] : FirstOrder.Ring.CompatibleRing R
--|   Given a Type `R` with instances for each of the `Ring` operations, make a
--|   `Language.ring.Structure R` instance, along with a proof that the operations given by the
--|   `Language.ring.Structure` are the same as those given by the `Add` or `Mul` etc. instances.
--|
--|   This definition can be used when applying a theorem about the model theory of rings to a
--|   literal ring `R`, by writing `let _ := compatibleRingOfRing R`. After this, if, for example,
--|   `R` is a field, then Lean will be able to find the instance for `Theory.field.Model R`, and it
--|   …
-- total

--| def FirstOrder.Ring.languageEquivEquivRingEquiv.{u_2, u_3} {R : Type u_2} {S : Type u_3}
--|    [NonAssocRing R] [NonAssocRing S] [FirstOrder.Ring.CompatibleRing R]
--|    [FirstOrder.Ring.CompatibleRing S] : FirstOrder.Language.ring.Equiv R S ≃ (R ≃+* S)
--|   An isomorphism in the language of rings is a ring isomorphism
-- total

--| abbrev FirstOrder.Ring.addOfRingStructure.{u_2} (R : Type u_2)
--|    [FirstOrder.Language.ring.Structure R] : Add R
--|   A def to put an `Add` instance on a type with a `Language.ring.Structure` instance.
--|
--|   To be used sparingly, usually only when defining a more useful definition like,
--|   `[Language.ring.Structure K] -> [Theory.field.Model K] -> Field K`
-- total

--| abbrev FirstOrder.Ring.mulOfRingStructure.{u_2} (R : Type u_2)
--|    [FirstOrder.Language.ring.Structure R] : Mul R
--|   A def to put an `Mul` instance on a type with a `Language.ring.Structure` instance.
--|
--|   To be used sparingly, usually only when defining a more useful definition like,
--|   `[Language.ring.Structure K] -> [Theory.field.Model K] -> Field K`
-- total

--| abbrev FirstOrder.Ring.negOfRingStructure.{u_2} (R : Type u_2)
--|    [FirstOrder.Language.ring.Structure R] : Neg R
--|   A def to put an `Neg` instance on a type with a `Language.ring.Structure` instance.
--|
--|   To be used sparingly, usually only when defining a more useful definition like,
--|   `[Language.ring.Structure K] -> [Theory.field.Model K] -> Field K`
-- total

--| abbrev FirstOrder.Ring.zeroOfRingStructure.{u_2} (R : Type u_2)
--|    [FirstOrder.Language.ring.Structure R] : Zero R
--|   A def to put an `Zero` instance on a type with a `Language.ring.Structure` instance.
--|
--|   To be used sparingly, usually only when defining a more useful definition like,
--|   `[Language.ring.Structure K] -> [Theory.field.Model K] -> Field K`
-- total

--| abbrev FirstOrder.Ring.oneOfRingStructure.{u_2} (R : Type u_2)
--|    [FirstOrder.Language.ring.Structure R] : One R
--|   A def to put an `One` instance on a type with a `Language.ring.Structure` instance.
--|
--|   To be used sparingly, usually only when defining a more useful definition like,
--|   `[Language.ring.Structure K] -> [Theory.field.Model K] -> Field K`
-- total

--| abbrev FirstOrder.Ring.compatibleRingOfRingStructure.{u_2} (R : Type u_2)
--|    [FirstOrder.Language.ring.Structure R] : FirstOrder.Ring.CompatibleRing R
--|   Given a Type `R` with a `Language.ring.Structure R`, the instance given by
--|   `addOfRingStructure` etc. are compatible with the `Language.ring.Structure` instance on `R`.
--|
--|   This definition is only to be used when `addOfRingStructure`, `mulOfRingStructure` etc are
--|   local instances.
-- total

/-! ## Tags of operations not declared in this module -/
