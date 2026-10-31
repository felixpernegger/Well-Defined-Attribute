# Overtagging: witnessed false alarms

Tags of `WellDefinedMathlib/` seen to produce obligations that are false or pointless for
honest statements. Unlike the per-library files, these are not judgement calls about a
convention. Each entry is a concrete statement whose obligations we watched fail, either in a
probe or in the miniF2F re-run (`Archive/benchmark/RESULTS.md`, finding 7). `✗` means the
auto-discharger did not close the obligation.

Probe statements are written as theorems, followed by `#well_defined_obligations`, with
`import Mathlib`, `WellDefinedOld` and `WellDefinedOldMathlib`.

## Wrong conditions (the obligation is false or unrelated to any junk)

### `sSup` / `sInf` / `iSup` / `iInf` on `ConditionallyCompleteLinearOrderBot`

[mirror](../WellDefinedMathlib/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean), tail
section. The tags are `sSup s if [s.Nonempty, BddAbove s]` and `sInf s if [s.Nonempty,
BddBelow s]`, the conditions of `ℝ`, reused for the class.

- **Half of each tag is wrong even on `ℕ`.** In a `ConditionallyCompleteLinearOrderBot`,
  `sSup ∅ = ⊥` is the true least upper bound, and every set is bounded below.
  - `(s : Set ℕ) (h : BddAbove s) : sSup s ≤ sSup s` gives `✗ BddAbove s → s.Nonempty`.
  - `(s : Set ℕ) (h : s.Nonempty) : sInf s ≤ sInf s` gives `✗ s.Nonempty → BddBelow s`.

  Correct: `sSup s if BddAbove s` and `sInf s if s.Nonempty`, and the same for `iSup` (no
  `Nonempty ι`) and `iInf` (no `BddBelow`).

  **Fixed** (2026-10-31): the class tags are now `sSup s if [BddAbove s]`, `sInf s if
  [s.Nonempty]`, `iSup f if [BddAbove (Set.range f)]` and `iInf f if [Nonempty ι]`, the
  hypotheses of Mathlib's lemmas (`le_csSup`, `Nat.sInf_mem`). The asymmetry is the order's:
  `⊥` exists, `⊤` does not, so `sSup ∅ = ⊥` is honest and `sInf ∅ = 0` on `ℕ` is junk. The ℝ
  tags keep the symmetric `[Nonempty, Bdd…]` pair. Estimated from the benchmark logs, no check
  flips (sSup keeps `BddAbove`, sInf keeps `Nonempty`); the change removes noise only, e.g.
  `Nonempty P` for `⨆ (_ : P), n`. Hand-written conditions modelled on the old tags (e.g.
  `G.circumference if [G.cycleLengths.Nonempty, BddAbove …]`) are now stronger than needed.
  Still open: `ℤ` has no tag (not a `ConditionallyCompleteLinearOrderBot`).
- **Every condition is wrong on complete lattices**: `ℝ≥0∞`, `ℕ∞`, `EReal`, and any
  `CompleteLinearOrder`. The class instance makes the tag fire there.
  - `(s : Set ℝ≥0∞) : sSup s ≤ ⊤` gives `✗ s.Nonempty` and `✗ BddAbove s`. The same happens
    for `sInf` on `ℝ≥0∞` and for `sSup` on `ℕ∞` and `EReal`.
  - `(f : ℕ → ℝ≥0∞) : ⨆ n, f n ≤ ⊤` gives `✗ Nonempty ℕ` and `✗ BddAbove (range f)`. The
    discharger cannot even close `Nonempty ℕ`.

  A pattern cannot exclude complete lattices. This needs either per-type tags (`ℕ`, `ℤ`?, `ℝ`
  already exist) or resolver support for "a more specific instance wins" or "skip if
  `CompleteLattice α` is found".

  **Fixed with per-type tags** (Erdős benchmark): `sSup`, `sInf`, `iSup`, `iInf` are total on
  `ℕ∞` ([mirror](../WellDefinedMathlib/Mathlib/Data/ENat/Lattice.lean)), `ℝ≥0∞`
  ([mirror](../WellDefinedMathlib/Mathlib/Basic/ENNReal/Basic.lean)) and `EReal`
  ([mirror](../WellDefinedMathlib/Mathlib/Data/EReal/Basic.lean)); the concrete type is more
  specific than the class pattern. Other complete lattices are still affected.
- **Spill-over through unfolding: `x⁻¹` on `ℝ≥0∞`.** `ENNReal`'s inverse is defined as
  `sInf {b | 1 ≤ x * b}`, and the checker sees through the instance.
  - `(x : ℝ≥0∞) : x⁻¹ ≤ ⊤` gives `✗ {b | 1 ≤ x * b}.Nonempty` and `✗ BddBelow {b | 1 ≤ x * b}`.

  `ℝ≥0∞`'s `⁻¹` is honest (`0⁻¹ = ∞`, `∞⁻¹ = 0`). Fixing the `sInf` tag removes it; otherwise
  tag `⁻¹` on `ℝ≥0∞` as total so that it isn't unfolded. Check `/` on `ℝ≥0∞` too, which is
  `a * b⁻¹` underneath the tail tag in `Basic/ENNReal/Basic.lean`.

### `limsup` / `liminf` / `limsSup` / `limsInf` on complete lattices

[mirror](../WellDefinedMathlib/Mathlib/Order/LiminfLimsup.lean). The tags take
`[ConditionallyCompleteLattice α]` and require `IsBounded`/`IsCobounded`. The comment there
says they are "always fine in complete lattices", but the obligations still have to be
discharged.

- `(u : ℕ → ℝ≥0∞) : limsup u atTop ≤ ⊤` gives `✗ IsBoundedUnder (· ≤ ·) atTop u` and
  `✗ IsCoboundedUnder (· ≤ ·) atTop u`.

These are true (`isBounded_le_of_top`, `isCobounded_le_of_bot`), but measure theory uses
`limsup` on `ℝ≥0∞` constantly, so this is a lot of noise. Fix it with a complete-lattice
exception, as for `sSup`, or with discharger lemmas.

**Fixed with per-type tags** for `limsup`/`liminf` (Erdős benchmark, e.g. Erdős 28 on `ℕ∞`):
total on `ℝ≥0∞` and `EReal` ([mirror](../WellDefinedMathlib/Mathlib/Order/Filter/ENNReal.lean))
and `ℕ∞` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/SpecificLimits/Normed.lean), the first
module importing both). `limsSup`/`limsInf` are not fixed.

## Honest-convention tags that are noisy (all marked Questionable)

These are deliberate restrictive choices, catalogued in [Mathlib.md](Mathlib.md). The probes
show what they cost.

- **`Polynomial.natDegree` / `leadingCoeff`, `p ≠ 0`.** `(p : ℚ[X]) (h : p.natDegree ≤ 3) : …`
  gives `✗ p ≠ 0` twice, once without any hypothesis, since `h` itself uses `natDegree`. "Degree
  at most 3" means to include `0`, so the obligation is false for the intended statement. This
  is the clearest case for dropping the tag, or for keeping it only on `leadingCoeff`.
- **`Order.succ` / `Order.pred`, `¬IsMax a` / `¬IsMin a`.**
  - `(n : ℕ) : Order.succ n = n + 1` gives `✗ ¬IsMax n`.
  - `(o : Ordinal) : o < Order.succ o` gives `✗ ¬IsMax o`.
  - `(n : ℕ) (h : 0 < n) : Order.pred n = n - 1` gives `✗ ¬IsMin n`.

  All are true (`not_isMax` under `NoMaxOrder`, `Nat.isMin_iff`), but missed. Either drop the
  tags, or keep them and teach the discharger `not_isMax`.
- **The clamps** `ENNReal.ofReal`, `Real.toNNReal` (and `Nat.floor`, `Rat.toNNRat`), `0 ≤ x`.
  `ENNReal.ofReal x ≤ ⊤` gives `✗ 0 ≤ x`. They're common as lengths `ofReal (b - a)`, where the
  clamp is intended.
- **`MeasureTheory.Measure.real`, `μ s ≠ ⊤`.** With `[IsProbabilityMeasure μ]`, `μ.real s ≤ 1`
  gives `✗ μ s ≠ ∞`, which `measure_ne_top` closes. This is a discharger gap rather than a wrong
  tag; adding `measure_ne_top` to the discharger would make it free.
- **`ZMod.val`, `n ≠ 0`.** With `[Fact p.Prime]`, `a.val < p` gives `✗ p ≠ 0`. That needs
  `Fact.out.ne_zero` or `NeZero` reasoning; also a discharger gap.
- **`Nat.digits`, `2 ≤ b`.** Base `1` (unary, `List.replicate n 1`) is documented. In miniF2F,
  v2s `mathd_numbertheory_48` (`digits b 57 = [1, 2, 3]` with `0 < b`) now fails as
  self-guarding: the documented base-1 value refutes the hypothesis on its own.
- **`Real.logb`, `b ≠ 1`.** `logb 1 x = 0` is undocumented, so the tag is right. In miniF2F it
  only ever produced the self-guarding `amc12a_2010_p11` (`b = 1` makes `x = 0`, refuted by
  `h₁`).

## Seeing through instances: true but surprising obligations

- **`‖z‖` on `ℂ`** gives `✗ 0 ≤ Complex.normSq z` from the `√` inside the norm. It is true but
  never meant. Tagging `‖·‖` on `ℂ` (or `Complex.abs`) as total would stop the unfolding. This
  was already noted as finding 6 in `RESULTS.md`.
- **`x⁻¹` on `ℝ≥0∞`**: see `sSup` above.

## Discharger gaps from the miniF2F re-run (not overtagging, but the same noise to users)

All these obligations are true, and each was proved by hand in the benchmark files:

- `0 < logb b x` from `1 < x` (`Real.logb_pos`), also with a cast `(n : ℝ)` from `1 < n`;
- `0 < a / b` from `1 < b ≤ a`;
- the `ℕ+` subtraction obligations `1 < n` from `Even n`, and `2 < n` from `1 < n ∧ Odd n`;
- `∃ a, f a = b` for `Function.invFun`, given a formula (`f = fun x ↦ x ^ 3 - 8`) or
  `Function.Bijective f`;
- `∀ k ∈ Finset.Icc 1 20, 0 < 5 ^ k ∧ 5 ^ k ≠ 1 ∧ 0 < 3 ^ k ^ 2` (from `logb` inside a sum).
  The discharger doesn't split the `∀ ∈`/`∧`;
- `z = 0 → 0 ≤ k ^ 2` (zpow with an even exponent).

## History

- `ZMod.cast` was first tagged `(n : R) = 0`, which is a morphism condition, while casting to `ℤ`
  for a representative is the common use. That was reverted to total during review, and gave
  the rule that a tag must hold in the common meaningful uses.
