module

public import Mathlib
public import WellDefined
public import WellDefinedMathlib
public meta import Lean.Elab.Tactic.Basic

/-! # Shared setup of the benchmarks of the new design

Imported by the benchmarks in `benchmark/` (ported from `Archive/benchmark/`): all tags of
`WellDefinedMathlib`, and named tactics for side conditions that `grind` misses, as in
`Archive/WellDefinedOldBenchmark.lean`. `wd_discharger` itself is not extended: it stays `grind`.
Obligations it leaves open are closed explicitly, in `@[well_defined … by …]` or
`attribute [well_defined by …] X`, with these tactics or by hand. Conditions of definitions are
explicit in the new design, so the tactics do not unfold predicates (old's `wd_unfold`).
-/

@[expose] public section

/-- Numeric side conditions (`Real.log 2 ≠ 0`, `0 < √3`, …) and hypothesis-aware arithmetic
(`∧`-hypotheses, `Finset` membership, casts). The miniF2F files keep their own copy. -/
macro "wd_arith" : tactic => `(tactic| first
  | positivity
  | (norm_num at *; done)
  | (norm_num [*] at *; done)
  | (intros
     try simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_range] at *
     casesm* _ ∧ _
     first
       | omega
       | (norm_cast <;> omega)
       | (apply ne_of_gt
          first
            | positivity
            | (norm_cast <;> omega)
            | nlinarith
            | (apply Real.log_pos; first | assumption | (norm_cast <;> omega) | linarith))
       | (apply ne_of_lt; nlinarith)
       | nlinarith))

/-- Side conditions of the research-level statements of LeanTriathlon: instances
(`CompleteSpace ℝ`), sums over and subsets of finite types, `0 ≤ normSq z`, `0 < log n` from a
lower bound on `n`, finite ranks of finite-dimensional spaces. -/
macro "wd_lt_tactics" : tactic => `(tactic| (
  intros
  first
    | infer_instance
    | exact Summable.of_finite
    | exact Set.toFinite _
    | exact Complex.normSq_nonneg _
    | exact Module.rank_lt_aleph0 _ _
    | (simp only [Module.rank_lt_aleph0, implies_true, and_self, true_and, and_true,
        Finset.mem_univ, forall_const]; done)
    | (apply Real.log_pos; first | (norm_cast; omega) | (norm_num at *; linarith))))

/-- `extremalNumber n H` needs `H.Free ⊥`: true when `H` has the edge `0 — 1` (cycles, cliques). -/
macro "wd_free_bot" : tactic => `(tactic| (
  intros
  apply SimpleGraph.free_bot
  rw [ne_eq, ← SimpleGraph.edgeSet_eq_empty, ← ne_eq, ← Set.nonempty_iff_ne_empty]
  exact ⟨s(0, 1), by simp [SimpleGraph.cycleGraph_adj]⟩))

/-- Recurring side conditions of the Erdős problems: clique and independence numbers of finite
graphs (`BddAbove`), `Nat.nth Nat.Prime n` (`n < encard` of the primes), densities relative to
`univ` (`∀ᶠ b, (univ ∩ Iio b).Nonempty`), products of positive factors, `NeZero`, monic
polynomials, primes, `φ n ≤ n`. -/
macro "wd_erdos" : tactic => `(tactic| (
  intros
  first
    | exact ⟨Fintype.card _, by rintro _ ⟨s, hs⟩; exact hs.card_eq ▸ s.card_le_univ⟩
    | (rw [Set.Infinite.encard_eq Nat.infinite_setOfPred_prime]; exact ENat.natCast_lt_top _)
    | exact Filter.eventually_atTop.2 ⟨1, fun b hb => ⟨0, by simp; omega⟩⟩
    | exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => by simp at hi; omega)
    | exact Nat.pos_of_ne_zero (NeZero.ne _)
    | (apply Polynomial.Monic.ne_zero; assumption)
    | (apply Nat.Prime.ne_one; assumption)
    | exact Nat.totient_le _))

/-- Introduce and split conjunctions (without introducing `¬`/`≠`), recursively. -/
macro "wd_split" : tactic => `(tactic| (
  intros
  repeat' first
    | (apply And.intro)
    | (fail_if_no_progress intros)))

/-- Recurring leaves of the Wikipedia problems, after `wd_split`: instances, numerals,
positivity, `Nat.nth` of the primes (also as `_root_.Prime`), `1 ≤ p` for primes, `Γ` at positive
arguments (`x ≠ -n`), dominating sets of finite graphs. -/
macro "wd_leaves" : tactic => `(tactic| (
  wd_split
  all_goals first
    | infer_instance
    | (norm_num at *; done)
    | positivity
    | (rw [Set.Infinite.encard_eq Nat.infinite_setOfPred_prime]; exact ENat.natCast_lt_top _)
    | (rw [Set.Infinite.encard_eq (by
          convert Nat.infinite_setOfPred_prime using 2; ext; exact Nat.prime_iff.symm)]
       exact ENat.natCast_lt_top _)
    | (apply le_of_lt; apply Nat.Prime.one_lt; assumption)
    | (apply ne_of_gt; exact lt_of_le_of_lt (neg_nonpos.2 (Nat.cast_nonneg _)) (by positivity))
    | exact ⟨Finset.univ, fun v => Or.inl (Finset.mem_coe.2 (Finset.mem_univ v))⟩))

/-- Obligations of a definition ported from the old design that follow from its own conditions
(which are the obligations of its body there): a condition itself, or an instance of a
`∀`-condition (the well-definedness of a later condition from an earlier one). -/
macro "wd_conds" : tactic => `(tactic| first
  -- Instance obligations (`CompleteSpace ℝ`, `IsProbabilityMeasure …`), which `grind` misses.
  | infer_instance
  | (intros
     first
       | assumption
       | solve_by_elim (maxDepth := 6)
       | grind)
  -- A conjunctive condition (`well_defined% (bar x)`), without introducing `≠`.
  | (casesm* _ ∧ _
     first
       | assumption
       | solve_by_elim (maxDepth := 6)
       | grind))

/-- Eventual side conditions `∀ᶠ x in l, p x` (the conditions of `Filter.Tendsto` and the other
filter operations): pointwise when `p` holds everywhere, otherwise for `x ≥ 16` along `atTop` on
`ℕ` or `ℝ` (also `cofinite` on `ℕ`), where `0 < log x`, `1 < log x`, `0 < log (log x)` and
`0 < √(log x)` are available. Each conjunct of `p` is closed separately. -/
macro "wd_eventually" : tactic => `(tactic| (
  intros
  try rw [Nat.cofinite_eq_atTop]
  first
    | exact Filter.Eventually.of_forall (by intros; grind)
    -- `show` fails cleanly on other filters; errors in `filter_upwards` would only be logged.
    | (show ∀ᶠ (_ : ℕ) in Filter.atTop, _
       filter_upwards [Filter.eventually_ge_atTop (16 : ℕ)] with n hn
       have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
       have h1 : (1 : ℝ) < n := by linarith
       have l1 : 1 < Real.log n := by
         rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
       have l0 : 0 < Real.log n := by linarith
       have l2 : 0 < Real.log (Real.log n) := Real.log_pos l1
       have s0 : 0 < √(Real.log n) := Real.sqrt_pos.2 l0
       and_intros <;> first
         | positivity | linarith | (norm_cast; omega) | (apply ne_of_gt; assumption)
         | (apply ne_of_gt; positivity) | (apply ne_of_gt; apply Real.rpow_pos_of_pos; assumption)
         | grind
         -- Conjuncts under binders of the context (`∀ n ≤ x, 0 < ↑x`).
         | (intros; first
           | positivity | linarith | (norm_cast; omega) | (apply ne_of_gt; assumption)
           | (apply ne_of_gt; positivity)
           | (apply ne_of_gt; apply Real.rpow_pos_of_pos; assumption) | grind))
    | (show ∀ᶠ (_ : ℝ) in Filter.atTop, _
       filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with n h16
       have h1 : (1 : ℝ) < n := by linarith
       have l1 : 1 < Real.log n := by
         rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
       have l0 : 0 < Real.log n := by linarith
       have l2 : 0 < Real.log (Real.log n) := Real.log_pos l1
       have s0 : 0 < √(Real.log n) := Real.sqrt_pos.2 l0
       and_intros <;> first
         | positivity | linarith | (apply ne_of_gt; assumption)
         | (apply ne_of_gt; positivity) | (apply ne_of_gt; apply Real.rpow_pos_of_pos; assumption)
         | grind
         | (intros; first
           | positivity | linarith | (apply ne_of_gt; assumption) | (apply ne_of_gt; positivity)
           | (apply ne_of_gt; apply Real.rpow_pos_of_pos; assumption) | grind))))

open Lean Meta Elab Tactic in
/-- The goals left after opening the `∀ᶠ` goal `g` pointwise (`Filter.Eventually.of_forall`, also
nested ones), splitting `∧` and introducing `∀`/`→` binders (syntactically, so `≠` and `¬` stay):
variables keep their names, hypotheses are inaccessible. -/
meta partial def wdOpenPointwise (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).headBeta
  if t.isAppOfArity ``Filter.Eventually 3 then
    let n := match t.getArg! 1 with | .lam n .. => n | _ => `x
    let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``Filter.Eventually.of_forall) | return [g]
    let (_, g') ← g'.intro n
    return ← wdOpenPointwise g'
  if t.isAppOfArity ``And 2 then
    return (← (← g.apply (mkConst ``And.intro)).mapM wdOpenPointwise).flatten
  if let .forallE n d _ _ := t then
    let (_, g') ← if ← isProp d then g.intro1 else g.intro n
    return ← wdOpenPointwise g'
  return [g]

open Lean Meta Elab Tactic in
/-- Opens the `∀ᶠ` goals pointwise (see `wdOpenPointwise`), so that proofs written for the
pointwise obligations (before `Filter.Eventually` was tagged) apply, and tries `grind` on the
pieces, as the discharger did. Other goals are left as they are. -/
elab "wd_pointwise" : tactic => do
  let mut out := []
  for g in ← getGoals do
    let t := (← instantiateMVars (← g.getType)).headBeta
    unless t.isAppOfArity ``Filter.Eventually 3 do out := out ++ [g]; continue
    for g' in ← (try wdOpenPointwise g catch _ => pure [g]) do
      setGoals [g']
      evalTactic (← `(tactic| try grind))
      out := out ++ (← getGoals)
  setGoals out
