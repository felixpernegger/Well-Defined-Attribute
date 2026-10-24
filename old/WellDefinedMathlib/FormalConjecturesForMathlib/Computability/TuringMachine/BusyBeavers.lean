import FormalConjecturesForMathlib.Computability.TuringMachine.BusyBeavers
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.ENat.Basic
import WellDefinedMathlib.Mathlib.Data.Finset.Max
import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Computability.TuringMachine.BusyBeavers`

Mirror of `FormalConjecturesForMathlib.Computability.TuringMachine.BusyBeavers` (see
`old/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Computability.TuringMachine.BusyBeavers`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Turing.BusyBeaver.Machine.{u_1, u_2} (Γ : Type u_1) (Λ : Type u_2) [Inhabited Λ] :
--|    Type (max (max u_1 u_2) u_1 u_2)
--|   A Post-Turing machine with symbol type `Γ` and label type `Λ` is a function which, given the
--|   current state `q : Λ` and the tape head `a : Γ`, either halts (returns `none`) or returns a
--|   new state `q' : Option Λ` and a `Stmt` describing what to do: a command to write a symbol and
--|   move left or right. Notice that there are two ways of halting at a given `(state, head)` pair:
--|   either the machine halts immediately (i.e. the function returns `none`), or the machine moves
--|   to the "halting state", i.e. `none : Option Λ` and performs one last action.
--|
--|   …
-- total

--| def Turing.BusyBeaver.Machine.step.{u_1, u_2} {Γ : Type u_1} {Λ : Type u_2} [Inhabited Λ]
--|    [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ) :
--|    Turing.BusyBeaver.Cfg Γ Λ → Option (Turing.BusyBeaver.Cfg Γ Λ)
--|   Execution semantics of the Turing machine.
-- total

--| def Turing.BusyBeaver.Machine.Reaches.{u_1, u_2} {Γ : Type u_1} {Λ : Type u_2}
--|    [Inhabited Λ] [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ) :
--|    Turing.BusyBeaver.Cfg Γ Λ → Turing.BusyBeaver.Cfg Γ Λ → Prop
--|   The statement `Reaches M s₁ s₂` means that `s₂` is obtained starting from `s₁` after a finite
--|   number of steps from `s₂`.
-- total

--| def Turing.BusyBeaver.Machine.init.{u_1, u_2} {Γ : Type u_1} {Λ : Type u_2} [Inhabited Λ]
--|    [Inhabited Γ] (l : List Γ) : Turing.BusyBeaver.Cfg Γ Λ
--|   The initial configuration.
-- total

--| def Turing.BusyBeaver.Machine.eval.{u_1, u_2} {Γ : Type u_1} {Λ : Type u_2} [Inhabited Λ]
--|    [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ) (l : List Γ) :
--|    Part (Turing.ListBlank Γ)
--|   Evaluate a Turing machine on initial input to a final state, if it terminates.
-- total

--| def Turing.BusyBeaver.Machine.multiStep.{u_1, u_2} {Γ : Type u_1} {Λ : Type u_2}
--|    [Inhabited Λ] [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ)
--|    (config : Turing.BusyBeaver.Cfg Γ Λ) (n : ℕ) : Option (Turing.BusyBeaver.Cfg Γ Λ)
-- total

--| def Turing.BusyBeaver.Machine.IsHaltingInput.{u_3, u_4} {Γ : Type u_3} {Λ : Type u_4}
--|    [Inhabited Λ] [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ) (l : List Γ) : Prop
--|   `M.IsHaltingInput l` is the predicate that `M` is a halting configuration for `M`.
-- total

--| def Turing.BusyBeaver.Machine.IsHaltingConfiguration.{u_3, u_4} {Γ : Type u_3}
--|    {Λ : Type u_4} [Inhabited Λ] [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ)
--|    (s : Turing.BusyBeaver.Cfg Γ Λ) : Prop
--|   `M.HaltsAtConfiguration s` is the predicate that `M` is a halting configuration for `M`.
-- total

--| def Turing.BusyBeaver.Machine.HaltsAfter.{u_3, u_4} {Γ : Type u_3} {Λ : Type u_4}
--|    [Inhabited Λ] [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ)
--|    (s : Turing.BusyBeaver.Cfg Γ Λ) (n : ℕ) : Prop
--|   The predicate that a machine starting at configuration `s` stops after at most `n` steps, i.e.
--|   reaches a configuration from which there are no defined transitions.
-- total

--| def Turing.BusyBeaver.Machine.haltingNumber.{u_3, u_4} {Γ : Type u_3} {Λ : Type u_4}
--|    [Inhabited Λ] [Inhabited Γ] (M : Turing.BusyBeaver.Machine Γ Λ) : ℕ∞
-- `sInf ∅ = ⊤` in `ℕ∞` for a machine that never halts.
-- total

/-! ## Tags of operations not declared in this module -/
