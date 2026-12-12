-- SPDX-License-Identifier: Apache-2.0
/-
T4. Compiled as one source unit over the upstream EllipticCoverage prerequisites.
The named sections retain their source comments and provenance. Status comments
inside historical sections refer only to the scope of those sections.
The unconditional results are in T4.Geometric and T4.Final at the end.
-/
import EllipticCoverage.M4Torsion.UniformBlockTorsion
import EllipticCoverage.M4Char0.ConcreteCharZeroCounts
import EllipticCoverage.M4Capstone.FactorialTheorem
import EllipticCoverage.M4Capstone.FactorialPartial
import EllipticCoverage.M4Collisions.FactorialBadFraction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Pow
import EllipticCoverage.M4Energy.ConcreteDyadicEnergy
import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Field.ZMod
import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import EllipticCoverage.M4Core.CurveModel
import EllipticCoverage.M1TwoTorsionSemaev.TwoTorsionChord
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Prime.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Int.ModEq
import EllipticCoverage.M4Semaev.SemaevBiconditional
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! ## SharpFactorialTail -/
section
/-
# A finite conditional interface for the sharpened factorial tail

This historical section supplies the finite tail estimates.

The geometric factorial-tail estimate is standard and already appears as
EllipticCoverage.M3DensityAssembly.geom_tail_sum_le in the source article.
Here a direct telescoping proof gives the same elementary estimate.
The intended new bridge is its use for eligible filtered orders with 16,
the exact normalisation, and a single finite Markov step.

The remaining sections connect these estimates to elliptic curves.
-/













set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.SharpFactorialTail

open Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable def weight (n : ℕ) : ℝ :=
  (16 : ℝ) ^ n / (n.factorial : ℝ)

lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  (weight_pos n).le

/-- Exact factorial recurrence, before applying any inequality. -/
lemma weight_recurrence (n : ℕ) :
    weight (n + 1) * ((n : ℝ) + 1) = 16 * weight n := by
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold weight
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [hf, hn]

lemma weight_halves (n : ℕ) (hn : 31 ≤ n) :
    2 * weight (n + 1) ≤ weight n := by
  have hnR : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp := weight_nonneg (n + 1)
  have hr := weight_recurrence n
  nlinarith [mul_nonneg hp (show 0 ≤ (n : ℝ) + 1 - 32 by linarith)]

/-- Finite telescoping avoids any convergence assumption. -/
lemma halving_sum_range_with_remainder
    (a : ℕ → ℝ) (start : ℕ)
    (hstep : ∀ n : ℕ, start ≤ n → 2 * a (n + 1) ≤ a n) :
    ∀ N : ℕ,
      (∑ i ∈ Finset.range N, a (start + i)) +
          2 * a (start + N) ≤ 2 * a start := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hnext := hstep (start + N) (by omega)
      have hidx : start + (N + 1) = start + N + 1 := by omega
      rw [hidx]
      linarith

lemma halving_sum_range
    (a : ℕ → ℝ) (start N : ℕ)
    (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (hstep : ∀ n : ℕ, start ≤ n → 2 * a (n + 1) ≤ a n) :
    (∑ i ∈ Finset.range N, a (start + i)) ≤ 2 * a start := by
  have h := halving_sum_range_with_remainder a start hstep N
  have hlast := hnonneg (start + N)
  linarith

lemma halving_sum_Ico
    (a : ℕ → ℝ) (start stop : ℕ)
    (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (hstep : ∀ n : ℕ, start ≤ n → 2 * a (n + 1) ≤ a n) :
    (∑ n ∈ Finset.Ico start stop, a n) ≤ 2 * a start := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact halving_sum_range a start (stop - start) hnonneg hstep

/-- The finite set can have gaps and can be empty. -/
lemma halving_sum_finset
    (a : ℕ → ℝ) (s : Finset ℕ) (base : ℕ) (q : ℝ)
    (hq : 0 ≤ q)
    (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (hstep : ∀ n : ℕ, base ≤ n → 2 * a (n + 1) ≤ a n)
    (hbase : ∀ n ∈ s, base ≤ n)
    (hsmall : ∀ n ∈ s, a n ≤ q) :
    (∑ n ∈ s, a n) ≤ 2 * q := by
  classical
  by_cases hs : s.Nonempty
  · let start := s.min' hs
    let stop := s.max' hs + 1
    have hstart : start ∈ s := s.min'_mem hs
    have hsub : s ⊆ Finset.Ico start stop := by
      intro n hn
      apply Finset.mem_Ico.mpr
      constructor
      · exact s.min'_le n hn
      · have hmax : n ≤ s.max' hs := s.le_max' n hn
        dsimp [stop]
        omega
    have hinterval :
        (∑ n ∈ Finset.Ico start stop, a n) ≤ 2 * a start := by
      apply halving_sum_Ico a start stop hnonneg
      intro n hn
      exact hstep n ((hbase start hstart).trans hn)
    calc
      (∑ n ∈ s, a n) ≤ ∑ n ∈ Finset.Ico start stop, a n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => hnonneg n)
      _ ≤ 2 * a start := hinterval
      _ ≤ 2 * q := by linarith [hsmall start hstart]
  · have hempty : s = ∅ := by
      by_contra hne
      exact hs (Finset.nonempty_iff_ne_empty.mpr hne)
    simp only [hempty, Finset.sum_empty]
    linarith

/-- In the application, T equals v_minus(P) times log(2P). -/
noncomputable def eligible (T : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 2 M).filter
    (fun n => T * (16 : ℝ) ^ n ≤ (n.factorial : ℝ))

lemma eligible_iff (T : ℝ) (M n : ℕ) :
    n ∈ eligible T M ↔
      2 ≤ n ∧ n ≤ M ∧ T * (16 : ℝ) ^ n ≤ (n.factorial : ℝ) := by
  simp only [eligible, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- A crude fixed bound excludes all early indices. Its numerical size
has no claimed relevance at a prescribed finite prime. -/
lemma eligible_ge_32 (T : ℝ) (M n : ℕ)
    (hT : (Nat.factorial 31 : ℝ) < T)
    (hn : n ∈ eligible T M) : 32 ≤ n := by
  have hTpos : 0 < T :=
    lt_trans (by positivity : (0 : ℝ) < (Nat.factorial 31 : ℝ)) hT
  have helig := (eligible_iff T M n).mp hn
  by_contra hlow
  have hn31 : n ≤ 31 := by omega
  have hfac : (n.factorial : ℝ) ≤ (Nat.factorial 31 : ℝ) := by
    exact_mod_cast Nat.factorial_le hn31
  have hpow : (1 : ℝ) ≤ (16 : ℝ) ^ n := by
    exact one_le_pow₀ (by norm_num)
  have hmul : T ≤ T * (16 : ℝ) ^ n :=
    le_mul_of_one_le_right hTpos.le hpow
  linarith [helig.2.2]

lemma weight_le_inv_of_eligible (T : ℝ) (M n : ℕ)
    (hT : 0 < T) (hn : n ∈ eligible T M) :
    weight n ≤ 1 / T := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have helig := (eligible_iff T M n).mp hn
  unfold weight
  rw [div_le_div_iff₀ hf hT]
  simpa only [one_mul, mul_one, mul_comm] using helig.2.2

/-- Filtered-tail bound with 16 in the eligibility condition. -/
theorem eligible_sum_le (T : ℝ) (M : ℕ)
    (hT : (Nat.factorial 31 : ℝ) < T) :
    (∑ n ∈ eligible T M, weight n) ≤ 2 / T := by
  have hTpos : 0 < T :=
    lt_trans (by positivity : (0 : ℝ) < (Nat.factorial 31 : ℝ)) hT
  have h := halving_sum_finset weight (eligible T M) 32 (1 / T)
    (by positivity) weight_nonneg
    (fun n hn => weight_halves n (by omega))
    (fun n hn => eligible_ge_32 T M n hT hn)
    (fun n hn => weight_le_inv_of_eligible T M n hTpos hn)
  calc
    (∑ n ∈ eligible T M, weight n) ≤ 2 * (1 / T) := h
    _ = 2 / T := by ring

/-- The finite cutoff may vary arbitrarily with the scale. -/
theorem eventually_eligible_sum_le
    (T : ℕ → ℝ) (M : ℕ → ℕ)
    (hT : Tendsto T atTop atTop) :
    ∀ᶠ k in atTop,
      (∑ n ∈ eligible (T k) (M k), weight n) ≤ 2 / T k := by
  have hlarge : ∀ᶠ k in atTop, (Nat.factorial 31 : ℝ) < T k :=
    hT.eventually (eventually_gt_atTop _)
  exact hlarge.mono (fun k hk => eligible_sum_le (T k) (M k) hk)

/-- The exact source mod-p summand, divided by X_minus^m times m!.
Lx denotes log(2 X_plus). -/
noncomputable def normalizedModTerm
    (C P Xm Xp Lx : ℝ) (m : ℕ) : ℝ :=
  C * ((m : ℝ) * (16 : ℝ) ^ m * Xp ^ (2 * m) * Lx / P) /
    (Xm ^ m * (m.factorial : ℝ))

/-- The two endpoint/log bounds imply the factor 16 without extra m
or an exponential endpoint-ratio loss. -/
theorem normalizedModTerm_le
    (C P Xm Xp Lx L : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hP : 0 < P) (hXm : 0 < Xm)
    (hXp : 0 ≤ Xp) (hL : 0 ≤ L)
    (hratio : Xp ^ (2 * m) / (P * Xm ^ m) ≤ 8)
    (hlog : (m : ℝ) * Lx ≤ 2 * L) :
    normalizedModTerm C P Xm Xp Lx m ≤
      16 * C * L * weight m := by
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hXmPow : Xm ^ m ≠ 0 := by positivity
  have hratioNonneg : 0 ≤ Xp ^ (2 * m) / (P * Xm ^ m) := by positivity
  have hw : 0 ≤ C * weight m := mul_nonneg hC (weight_nonneg m)
  have heq :
      normalizedModTerm C P Xm Xp Lx m =
        (C * weight m * ((m : ℝ) * Lx)) *
          (Xp ^ (2 * m) / (P * Xm ^ m)) := by
    unfold normalizedModTerm weight
    field_simp [ne_of_gt hP, hXmPow, hf]
  rw [heq]
  calc
    (C * weight m * ((m : ℝ) * Lx)) *
        (Xp ^ (2 * m) / (P * Xm ^ m))
      ≤ (C * weight m * (2 * L)) * 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog hw) hratio
          hratioNonneg (by positivity)
    _ = 16 * C * L * weight m := by ring

/-- The remainder bound is explicit. All eligible orders are paid at once. -/
theorem normalized_sum_le
    (C v L rho : ℝ) (M : ℕ) (b err : ℕ → ℝ)
    (hC : 0 ≤ C) (hv : 0 < v) (hL : 0 < L)
    (hlarge : (Nat.factorial 31 : ℝ) < v * L)
    (hpoint : ∀ m ∈ eligible (v * L) M,
      b m ≤ err m + 16 * C * L * weight m)
    (herr : (∑ m ∈ eligible (v * L) M, err m) ≤ rho) :
    (∑ m ∈ eligible (v * L) M, b m) ≤ rho + 32 * C / v := by
  have htail := eligible_sum_le (v * L) M hlarge
  have hfactor : 0 ≤ 16 * C * L := by positivity
  have hscaled :
      (16 * C * L) * (∑ m ∈ eligible (v * L) M, weight m)
        ≤ 32 * C / v := by
    calc
      (16 * C * L) * (∑ m ∈ eligible (v * L) M, weight m)
          ≤ (16 * C * L) * (2 / (v * L)) :=
            mul_le_mul_of_nonneg_left htail hfactor
      _ = 32 * C / v := by
        field_simp [ne_of_gt hv, ne_of_gt hL]
        ring
  calc
    (∑ m ∈ eligible (v * L) M, b m)
        ≤ ∑ m ∈ eligible (v * L) M,
          (err m + 16 * C * L * weight m) := Finset.sum_le_sum hpoint
    _ = (∑ m ∈ eligible (v * L) M, err m) +
        (16 * C * L) * (∑ m ∈ eligible (v * L) M, weight m) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ rho + 32 * C / v := add_le_add herr hscaled

/-- Finite Markov counting. No independence assumption occurs. -/
theorem finite_markov_count
    {ι : Type*} (s : Finset ι) (f : ι → ℝ) (tau : ℝ)
    (hnonneg : ∀ i ∈ s, 0 ≤ f i) :
    tau * ((s.filter (fun i => tau < f i)).card : ℝ)
      ≤ ∑ i ∈ s, f i := by
  classical
  let bad := s.filter (fun i => tau < f i)
  calc
    tau * (bad.card : ℝ) = ∑ i ∈ bad, tau := by simp [mul_comm]
    _ ≤ ∑ i ∈ bad, f i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ s, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => hnonneg i hi)

/-- A single finite Markov step controls the existence of a bad order. -/
theorem simultaneous_bad_fraction_le
    {ι : Type*} (s : Finset ι) (orders : Finset ℕ)
    (r : ι → ℕ → ℝ) (delta tau : ℝ)
    (hs : s.Nonempty) (htau : 0 < tau)
    (hnonneg : ∀ i ∈ s, ∀ m ∈ orders, 0 ≤ r i m)
    (hmean : (∑ i ∈ s, ∑ m ∈ orders, r i m) / (s.card : ℝ) ≤ delta) :
    ((s.filter (fun i => ∃ m ∈ orders, tau < r i m)).card : ℝ) /
        (s.card : ℝ) ≤ delta / tau := by
  classical
  let bad := s.filter (fun i => ∃ m ∈ orders, tau < r i m)
  let total := fun i => ∑ m ∈ orders, r i m
  have hcard : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hbad :
      tau * (bad.card : ℝ) ≤ ∑ i ∈ s, total i := by
    calc
      tau * (bad.card : ℝ) = ∑ i ∈ bad, tau := by simp [mul_comm]
      _ ≤ ∑ i ∈ bad, total i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨his, m, hm, hmr⟩ := Finset.mem_filter.mp hi
        have hsingle : r i m ≤ total i :=
          Finset.single_le_sum (hnonneg i his) hm
        exact hmr.le.trans hsingle
      _ ≤ ∑ i ∈ s, total i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => Finset.sum_nonneg (hnonneg i hi))
  have hsum : (∑ i ∈ s, total i) ≤ delta * (s.card : ℝ) :=
    (div_le_iff₀ hcard).mp hmean
  apply (div_le_div_iff₀ hcard htau).mpr
  dsimp [bad] at hbad
  nlinarith

theorem simultaneous_bad_fraction_sqrt
    {ι : Type*} (s : Finset ι) (orders : Finset ℕ)
    (r : ι → ℕ → ℝ) (delta : ℝ)
    (hs : s.Nonempty) (hdelta : 0 < delta)
    (hnonneg : ∀ i ∈ s, ∀ m ∈ orders, 0 ≤ r i m)
    (hmean : (∑ i ∈ s, ∑ m ∈ orders, r i m) / (s.card : ℝ) ≤ delta) :
    ((s.filter (fun i => ∃ m ∈ orders, Real.sqrt delta < r i m)).card : ℝ) /
        (s.card : ℝ) ≤ Real.sqrt delta := by
  simpa only [Real.div_sqrt] using
    simultaneous_bad_fraction_le s orders r delta (Real.sqrt delta)
      hs (Real.sqrt_pos.mpr hdelta) hnonneg hmean

/-- Complete finite bridge: per-order mean bounds, an explicit remainder,
the filtered factorial tail, Fubini, and one simultaneous Markov estimate. -/
theorem factorial_tail_markov
    {ι : Type*} (s : Finset ι) (M : ℕ)
    (r : ι → ℕ → ℝ) (err : ℕ → ℝ) (C v L rho tau : ℝ)
    (hs : s.Nonempty) (hC : 0 ≤ C)
    (hv : 0 < v) (hL : 0 < L) (htau : 0 < tau)
    (hlarge : (Nat.factorial 31 : ℝ) < v * L)
    (hnonneg : ∀ i ∈ s, ∀ m ∈ eligible (v * L) M, 0 ≤ r i m)
    (hpoint : ∀ m ∈ eligible (v * L) M,
      (∑ i ∈ s, r i m) / (s.card : ℝ) ≤
        err m + 16 * C * L * weight m)
    (herr : (∑ m ∈ eligible (v * L) M, err m) ≤ rho) :
    ((s.filter (fun i => ∃ m ∈ eligible (v * L) M, tau < r i m)).card : ℝ) /
      (s.card : ℝ) ≤ (rho + 32 * C / v) / tau := by
  have hsum := normalized_sum_le C v L rho M
    (fun m => (∑ i ∈ s, r i m) / (s.card : ℝ)) err
    hC hv hL hlarge hpoint herr
  have hmean :
      (∑ i ∈ s, ∑ m ∈ eligible (v * L) M, r i m) / (s.card : ℝ)
        ≤ rho + 32 * C / v := by
    calc
      (∑ i ∈ s, ∑ m ∈ eligible (v * L) M, r i m) / (s.card : ℝ)
          = (∑ m ∈ eligible (v * L) M, ∑ i ∈ s, r i m) / (s.card : ℝ) := by
            rw [Finset.sum_comm]
      _ = ∑ m ∈ eligible (v * L) M, (∑ i ∈ s, r i m) / (s.card : ℝ) := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_mul]
      _ ≤ rho + 32 * C / v := hsum
  exact simultaneous_bad_fraction_le s (eligible (v * L) M) r
    (rho + 32 * C / v) tau hs htau hnonneg hmean

/-- The bound produced by the finite aggregation vanishes under the two
explicit scalar limit hypotheses. -/
theorem remainder_plus_inverse_tendsto_zero
    (C : ℝ) (rho v : ℕ → ℝ)
    (hrho : Tendsto rho atTop (𝓝 0))
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k => rho k + 32 * C / v k) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k => 32 * C / v k) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hv).const_mul (32 * C)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using h
  simpa only [add_zero] using hrho.add hinv

/-- Conditional convergence of the simultaneously bad fraction.  The
hypotheses are eventually quantified, so empty initial prime blocks and
other finite initial exceptions do not have to be concealed. -/
theorem simultaneous_bad_fraction_tendsto_zero
    {ι : Type*} (s : ℕ → Finset ι) (orders : ℕ → Finset ℕ)
    (r : ℕ → ι → ℕ → ℝ) (delta : ℕ → ℝ)
    (hlim : Tendsto delta atTop (𝓝 0))
    (hconditions : ∀ᶠ k in atTop,
      (s k).Nonempty ∧ 0 < delta k ∧
      (∀ i ∈ s k, ∀ m ∈ orders k, 0 ≤ r k i m) ∧
      (∑ i ∈ s k, ∑ m ∈ orders k, r k i m) / ((s k).card : ℝ) ≤ delta k) :
    Tendsto
      (fun k =>
        (((s k).filter
          (fun i => ∃ m ∈ orders k, Real.sqrt (delta k) < r k i m)).card : ℝ) /
          ((s k).card : ℝ))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (delta k)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  refine squeeze_zero' (Filter.Eventually.of_forall (fun k => ?_)) ?_ hsqrt
  · positivity
  · exact hconditions.mono (fun k hk =>
      simultaneous_bad_fraction_sqrt (s k) (orders k) (r k) (delta k)
        hk.1 hk.2.1 hk.2.2.1 hk.2.2.2)

end IntervalSums.SharpFactorialTail
end


/-! ## WeightedTransfer -/
section
/-
Finite weighted transfer for the T16 extension.
The geometric tail is standard. This interface does not assert an elliptic
estimate: the required per-order means remain explicit assumptions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.WeightedTransfer

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem geometric_sum_range_with_remainder
    (a : ℕ → ℝ) (start : ℕ) (q : ℝ)
    (hstep : ∀ n : ℕ, start ≤ n → a (n + 1) ≤ q * a n) :
    ∀ N : ℕ, (1 - q) * (∑ i ∈ Finset.range N, a (start + i)) +
      a (start + N) ≤ a start := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hn := hstep (start + N) (by omega)
    have hi : start + (N + 1) = start + N + 1 := by omega
    rw [hi]
    nlinarith

theorem geometric_sum_Ico
    (a : ℕ → ℝ) (start stop : ℕ) (q : ℝ)
    (hq : q < 1) (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (hstep : ∀ n : ℕ, start ≤ n → a (n + 1) ≤ q * a n) :
    (∑ n ∈ Finset.Ico start stop, a n) ≤ a start / (1 - q) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := geometric_sum_range_with_remainder a start q hstep (stop - start)
  apply (le_div_iff₀ (by linarith : 0 < 1 - q)).mpr
  nlinarith [hnonneg (start + (stop - start))]

/-- Gaps and the empty set are allowed; no infinite series is needed. -/
theorem geometric_sum_finset
    (a : ℕ → ℝ) (s : Finset ℕ) (base : ℕ) (q T : ℝ)
    (hq : q < 1) (hT : 0 < T)
    (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (hstep : ∀ n : ℕ, base ≤ n → a (n + 1) ≤ q * a n)
    (hbase : ∀ n ∈ s, base ≤ n)
    (heligible : ∀ n ∈ s, a n ≤ 1 / T) :
    (∑ n ∈ s, a n) ≤ 1 / ((1 - q) * T) := by
  by_cases hs : s.Nonempty
  · let start := s.min' hs
    let stop := s.max' hs + 1
    have hstart : start ∈ s := s.min'_mem hs
    have hsub : s ⊆ Finset.Ico start stop := by
      intro n hn
      refine Finset.mem_Ico.mpr ⟨s.min'_le n hn, ?_⟩
      have hmax := s.le_max' n hn
      dsimp [stop]
      omega
    have hb : (∑ n ∈ Finset.Ico start stop, a n) ≤ a start / (1 - q) := by
      apply geometric_sum_Ico a start stop q hq hnonneg
      intro n hn
      exact hstep n ((hbase start hstart).trans hn)
    calc
      (∑ n ∈ s, a n) ≤ ∑ n ∈ Finset.Ico start stop, a n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hnonneg n)
      _ ≤ a start / (1 - q) := hb
      _ ≤ (1 / T) / (1 - q) :=
        div_le_div_of_nonneg_right (heligible start hstart) (by linarith)
      _ = 1 / ((1 - q) * T) := by rw [div_div, mul_comm T (1 - q)]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [he, Finset.sum_empty]
    positivity

noncomputable def normalizedWeight (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  w n / (n.factorial : ℝ)

/-- Exact positive-weight factorial interface. Early indices are excluded
explicitly; for a scale tending to infinity this is a finite condition. -/
theorem weighted_factorial_tail
    (w : ℕ → ℝ) (s : Finset ℕ) (base : ℕ) (q T : ℝ)
    (hq : q < 1) (hT : 0 < T) (hw : ∀ n : ℕ, 0 ≤ w n)
    (hstep : ∀ n : ℕ, base ≤ n →
      normalizedWeight w (n + 1) ≤ q * normalizedWeight w n)
    (hbase : ∀ n ∈ s, base ≤ n)
    (heligible : ∀ n ∈ s, T * w n ≤ (n.factorial : ℝ)) :
    (∑ n ∈ s, normalizedWeight w n) ≤ 1 / ((1 - q) * T) := by
  apply geometric_sum_finset (normalizedWeight w) s base q T hq hT
  · intro n
    exact div_nonneg (hw n) (by positivity)
  · exact hstep
  · exact hbase
  · intro n hn
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    dsimp [normalizedWeight]
    rw [div_le_div_iff₀ hf hT]
    simpa only [one_mul, mul_one, mul_comm] using heligible n hn

/-- A mean bound usable with exponential or polynomial-exponential weights. -/
theorem weighted_mean_bound
    (a : ℕ → ℝ) (s : Finset ℕ) (base : ℕ)
    (q C v L rho : ℝ) (b err : ℕ → ℝ)
    (hq : q < 1) (hC : 0 ≤ C) (hv : 0 < v) (hL : 0 < L)
    (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (hstep : ∀ n : ℕ, base ≤ n → a (n + 1) ≤ q * a n)
    (hbase : ∀ n ∈ s, base ≤ n)
    (heligible : ∀ n ∈ s, a n ≤ 1 / (v * L))
    (hpoint : ∀ n ∈ s, b n ≤ err n + 16 * C * L * a n)
    (herr : (∑ n ∈ s, err n) ≤ rho) :
    (∑ n ∈ s, b n) ≤ rho + 16 * C / ((1 - q) * v) := by
  have ht := geometric_sum_finset a s base q (v * L) hq
    (mul_pos hv hL) hnonneg hstep hbase heligible
  have hqpos : 0 < 1 - q := by linarith
  calc
    (∑ n ∈ s, b n) ≤ ∑ n ∈ s, (err n + 16 * C * L * a n) :=
      Finset.sum_le_sum hpoint
    _ = (∑ n ∈ s, err n) + (16 * C * L) * (∑ n ∈ s, a n) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ rho + (16 * C * L) * (1 / ((1 - q) * (v * L))) :=
      add_le_add herr (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = rho + 16 * C / ((1 - q) * v) := by
      field_simp [ne_of_gt hqpos, ne_of_gt hv, ne_of_gt hL]

/-- Single simultaneous Markov estimate; no independence is assumed. -/
theorem weighted_tail_markov
    {ι : Type*} (primes : Finset ι) (orders : Finset ℕ)
    (a : ℕ → ℝ) (base : ℕ) (q C v L rho tau : ℝ)
    (r : ι → ℕ → ℝ) (err : ℕ → ℝ)
    (hs : primes.Nonempty) (hq : q < 1) (hC : 0 ≤ C)
    (hv : 0 < v) (hL : 0 < L) (htau : 0 < tau)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    (hstep : ∀ n : ℕ, base ≤ n → a (n + 1) ≤ q * a n)
    (hbase : ∀ n ∈ orders, base ≤ n)
    (heligible : ∀ n ∈ orders, a n ≤ 1 / (v * L))
    (hr : ∀ i ∈ primes, ∀ n ∈ orders, 0 ≤ r i n)
    (hpoint : ∀ n ∈ orders, (∑ i ∈ primes, r i n) / (primes.card : ℝ) ≤
      err n + 16 * C * L * a n)
    (herr : (∑ n ∈ orders, err n) ≤ rho) :
    ((primes.filter (fun i => ∃ n ∈ orders, tau < r i n)).card : ℝ) /
      (primes.card : ℝ) ≤ (rho + 16 * C / ((1 - q) * v)) / tau := by
  have h := weighted_mean_bound a orders base q C v L rho
    (fun n => (∑ i ∈ primes, r i n) / (primes.card : ℝ)) err
    hq hC hv hL ha hstep hbase heligible hpoint herr
  have hm : (∑ i ∈ primes, ∑ n ∈ orders, r i n) / (primes.card : ℝ) ≤
      rho + 16 * C / ((1 - q) * v) := by
    calc
      (∑ i ∈ primes, ∑ n ∈ orders, r i n) / (primes.card : ℝ) =
          (∑ n ∈ orders, ∑ i ∈ primes, r i n) / (primes.card : ℝ) := by
            rw [Finset.sum_comm]
      _ = ∑ n ∈ orders, (∑ i ∈ primes, r i n) / (primes.card : ℝ) := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
      _ ≤ rho + 16 * C / ((1 - q) * v) := h
  exact SharpFactorialTail.simultaneous_bad_fraction_le primes orders r
    (rho + 16 * C / ((1 - q) * v)) tau hs htau hr hm

end IntervalSums.WeightedTransfer
end


/-! ## BaseFourTail -/
section
/- A proved finite tail for base four. The arithmetic elliptic input is not
   asserted by this module. The proof is a specialization of the weighted
   geometric tail, with the original T16 proof structure acknowledged. -/

set_option autoImplicit false

namespace IntervalSums.BaseFourTail

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def weight (n : ℕ) : ℝ := (4 : ℝ) ^ n / (n.factorial : ℝ)

noncomputable def eligible (T : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 2 M).filter (fun n => T * (4 : ℝ) ^ n ≤ (n.factorial : ℝ))

theorem weight_recurrence (n : ℕ) :
    weight (n + 1) * ((n : ℝ) + 1) = 4 * weight n := by
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold weight
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [hf, hn]

theorem weight_halves (n : ℕ) (hn : 7 ≤ n) :
    weight (n + 1) ≤ (1 / 2 : ℝ) * weight n := by
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ weight (n + 1) := by unfold weight; positivity
  have hr := weight_recurrence n
  nlinarith [mul_nonneg hp (show 0 ≤ (n : ℝ) + 1 - 8 by linarith)]

theorem eligible_ge_eight (T : ℝ) (M n : ℕ)
    (hT : (Nat.factorial 7 : ℝ) < T) (hn : n ∈ eligible T M) : 8 ≤ n := by
  have hTpos : 0 < T :=
    lt_trans (by positivity : (0 : ℝ) < (Nat.factorial 7 : ℝ)) hT
  have helig := (Finset.mem_filter.mp hn).2
  by_contra hlow
  have hn7 : n ≤ 7 := by omega
  have hfac : (n.factorial : ℝ) ≤ (Nat.factorial 7 : ℝ) := by
    exact_mod_cast Nat.factorial_le hn7
  have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hmul := le_mul_of_one_le_right hTpos.le hpow
  linarith

/-- Empty eligible sets and arbitrary upper cutoffs are included. -/
theorem eligible_sum_le (T : ℝ) (M : ℕ)
    (hT : (Nat.factorial 7 : ℝ) < T) :
    (∑ n ∈ eligible T M, weight n) ≤ 2 / T := by
  have hTpos : 0 < T :=
    lt_trans (by positivity : (0 : ℝ) < (Nat.factorial 7 : ℝ)) hT
  have h := WeightedTransfer.geometric_sum_finset weight (eligible T M) 8
    (1 / 2) T (by norm_num) hTpos
    (fun n => by unfold weight; positivity)
    (fun n hn => weight_halves n (by omega))
    (fun n hn => eligible_ge_eight T M n hT hn)
    (fun n hn => by
      have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      have helig := (Finset.mem_filter.mp hn).2
      unfold weight
      rw [div_le_div_iff₀ hf hTpos]
      simpa only [one_mul, mul_one, mul_comm] using helig)
  convert h using 1
  ring

end IntervalSums.BaseFourTail
end


/-! ## SharpFactorialAsymptotics -/
section
/-
# Uniform floor endpoint estimates for the factorial16 theorem

This module uses only Mathlib. It proves the concrete endpoint assumptions
needed by SharpFactorialTail, for every integer order in the growing range
2 <= m <= K log log(2P). The proof is independent of elliptic curves.

The elementary Bernoulli argument and log-power comparison are adapted from
EllipticCoverage.M4Core.Asymptotics and M4Capstone.FactorialPartial; no theorem
from that project is imported or assumed here.
-/









set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.SharpFactorialAsymptotics

open Filter
open scoped Topology

noncomputable def X_minus (P m : ℕ) : ℕ :=
  Nat.floor ((P : ℝ) ^ (1 / (m : ℝ)))

noncomputable def X_plus (P m : ℕ) : ℕ :=
  Nat.floor (((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)))

lemma log_two_mul_tendsto_atTop :
    Tendsto (fun P : ℕ => Real.log (2 * (P : ℝ))) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    tendsto_natCast_atTop_atTop

/-- A fixed power of the logarithm is below every root in the growing range.
Only the square is needed for the sharp endpoint estimate. -/
lemma eventually_log_sq_le_root (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      Real.log (2 * (P : ℝ)) ^ 2 ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := log_two_mul_tendsto_atTop
  have hsmall : (fun P : ℕ => Real.log (T P) ^ 2) =o[atTop] T := by
    simpa only [Function.comp_def, id_eq] using
      (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto hT
  have hc : 0 < 1 / (8 * K) := by positivity
  filter_upwards [hsmall.def hc, hT.eventually (eventually_gt_atTop (2 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with P hb hT2 hP
  intro m hm hRange
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have hTpos : 0 < T P := by linarith
  have hlogTpos : 0 < Real.log (T P) := Real.log_pos (by linarith)
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hb' : Real.log (T P) ^ 2 ≤ (1 / (8 * K)) * T P := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log (T P))), abs_of_pos hTpos]
      using hb
  have hsmall' : 8 * K * Real.log (T P) ^ 2 ≤ T P := by
    have h := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 8 * K by positivity)
    have heq : (8 * K) * ((1 / (8 * K)) * T P) = T P := by
      field_simp [ne_of_gt hK]
    rw [heq] at h
    exact h
  have hlogP : Real.log (P : ℝ) = T P - Real.log 2 := by
    dsimp [T]
    rw [Real.log_mul (by norm_num) (ne_of_gt hPpos)]
    ring
  have hquarter : T P / 4 ≤ Real.log (P : ℝ) := by
    rw [hlogP]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hbound : (m : ℝ) * (2 * Real.log (T P)) ≤ Real.log (P : ℝ) := by
    have hm' := mul_le_mul_of_nonneg_right hRange hlogTpos.le
    change (m : ℝ) * Real.log (T P) ≤
      (K * Real.log (T P)) * Real.log (T P) at hm'
    nlinarith
  rw [← Real.exp_log (by positivity : 0 < T P ^ 2),
    ← Real.exp_log (Real.rpow_pos_of_pos hPpos (1 / (m : ℝ)))]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow, Real.log_rpow hPpos]
  norm_num only [Nat.cast_ofNat]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hmpos]
  nlinarith [hbound]

/-- An exact finite upper estimate, with the floor still present. -/
lemma floor_root_pow_le (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (hm : 1 ≤ m) :
    (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ) ^ m ≤ a := by
  have hf : (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ) ≤ a ^ (1 / (m : ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg ha _)
  have h := pow_le_pow_left₀ (by positivity :
    (0 : ℝ) ≤ (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ)) hf m
  have hp : (a ^ (1 / (m : ℝ))) ^ m = a := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow ha (by omega)
  rwa [hp] at h

/-- Bernoulli's inequality controls all floor losses at once. -/
lemma half_le_floor_root_pow (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 1 ≤ m)
    (hroot : 2 * (m : ℝ) ≤ a ^ (1 / (m : ℝ))) :
    a / 2 ≤ (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ) ^ m := by
  let b : ℝ := a ^ (1 / (m : ℝ))
  have hbpos : 0 < b := Real.rpow_pos_of_pos ha _
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hfloor : b - 1 ≤ (Nat.floor b : ℝ) := by
    have h := Nat.lt_floor_add_one b
    linarith
  have hp : b ^ m = a := by
    dsimp [b]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow ha.le (by omega)
  have hinv : 1 / b ≤ 1 := (div_le_one hbpos).mpr hb1
  have hbern : 1 - (m : ℝ) * (1 / b) ≤ (1 - 1 / b) ^ m := by
    have h := one_add_mul_le_pow (a := -(1 / b)) (by linarith) m
    simpa only [sub_eq_add_neg, mul_neg] using h
  have hsmall : (m : ℝ) * (1 / b) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hbpos]
    dsimp [b]
    linarith
  have hfactor : (b - 1) ^ m = a * (1 - 1 / b) ^ m := by
    have heq : b - 1 = b * (1 - 1 / b) := by field_simp [ne_of_gt hbpos]
    rw [heq, mul_pow, hp]
  calc
    a / 2 ≤ a * (1 - (m : ℝ) * (1 / b)) := by nlinarith
    _ ≤ a * (1 - 1 / b) ^ m := mul_le_mul_of_nonneg_left hbern ha.le
    _ = (b - 1) ^ m := hfactor.symm
    _ ≤ (Nat.floor b : ℝ) ^ m := pow_le_pow_left₀ (by linarith) hfloor m

/-- The lower endpoint loses at most one half, uniformly over growing m. -/
theorem eventually_half_le_X_minus_pow (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      (P : ℝ) / 2 ≤ (X_minus P m : ℝ) ^ m := by
  filter_upwards [eventually_log_sq_le_root K hK,
    log_two_mul_tendsto_atTop.eventually (eventually_ge_atTop (max 1 (2 * K))),
    eventually_ge_atTop (1 : ℕ)] with P hroot hT hP
  intro m hm hRange
  have hT1 : 1 ≤ Real.log (2 * (P : ℝ)) := (le_max_left _ _).trans hT
  have hTK : 2 * K ≤ Real.log (2 * (P : ℝ)) := (le_max_right _ _).trans hT
  have hlogT : Real.log (Real.log (2 * (P : ℝ))) ≤ Real.log (2 * (P : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.log (2 * (P : ℝ)) by linarith)
    linarith
  have hmT : (m : ℝ) ≤ K * Real.log (2 * (P : ℝ)) :=
    hRange.trans (mul_le_mul_of_nonneg_left hlogT hK.le)
  have htwom : 2 * (m : ℝ) ≤ Real.log (2 * (P : ℝ)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hTK (show 0 ≤ Real.log (2 * (P : ℝ)) by linarith)]
  exact half_le_floor_root_pow (P : ℝ) (by positivity) m (by omega)
    (htwom.trans (hroot m hm hRange))

lemma X_plus_pow_le (P m : ℕ) (hm : 1 ≤ m) :
    (X_plus P m : ℝ) ^ m ≤ 2 * (P : ℝ) := by
  simpa only [X_plus, Nat.cast_mul, Nat.cast_ofNat] using
    floor_root_pow_le ((2 * P : ℕ) : ℝ) (by positivity) m hm

lemma X_minus_le_X_plus (P m : ℕ) : X_minus P m ≤ X_plus P m := by
  apply Nat.floor_mono
  apply Real.rpow_le_rpow (by positivity)
  · push_cast
    nlinarith [show (0 : ℝ) ≤ (P : ℝ) by positivity]
  · positivity

/-- The sharp constant comes from (2P)^2 divided by P(P/2). -/
lemma endpoint_ratio_le_eight (P m : ℕ) (hP : 0 < P) (hm : 1 ≤ m)
    (hlower : (P : ℝ) / 2 ≤ (X_minus P m : ℝ) ^ m) :
    (X_plus P m : ℝ) ^ (2 * m) /
      ((P : ℝ) * (X_minus P m : ℝ) ^ m) ≤ 8 := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hpowpos : (0 : ℝ) < (X_minus P m : ℝ) ^ m := by linarith
  have hupper := X_plus_pow_le P m hm
  have hpow_nonneg : 0 ≤ (X_plus P m : ℝ) ^ m := by positivity
  have hsq : ((X_plus P m : ℝ) ^ m) ^ 2 ≤ (2 * (P : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hpow_nonneg hupper 2
  have hden := mul_le_mul_of_nonneg_left hlower hPpos.le
  rw [div_le_iff₀ (mul_pos hPpos hpowpos)]
  rw [show 2 * m = m * 2 by omega, pow_mul]
  nlinarith

theorem eventually_endpoint_ratio_le_eight (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      (X_plus P m : ℝ) ^ (2 * m) /
        ((P : ℝ) * (X_minus P m : ℝ) ^ m) ≤ 8 := by
  filter_upwards [eventually_half_le_X_minus_pow K hK,
    eventually_ge_atTop (1 : ℕ)] with P hlow hP
  intro m hm hrange
  exact endpoint_ratio_le_eight P m (by omega) (by omega) (hlow m hm hrange)

lemma X_minus_pos (P m : ℕ) (hP : 1 ≤ P) : 0 < X_minus P m := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_rpow (by exact_mod_cast hP) (by positivity)

/-- Eventually the order itself is below log(2P), uniformly over the range. -/
lemma eventually_order_le_block_log (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      (m : ℝ) ≤ Real.log (2 * (P : ℝ)) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := log_two_mul_tendsto_atTop
  have hsmall : (fun P : ℕ => Real.log (T P)) =o[atTop] T := by
    simpa only [Function.comp_def, id_eq, pow_one] using
      (Real.isLittleO_pow_log_id_atTop (n := 1)).comp_tendsto hT
  filter_upwards [hsmall.def (by positivity : 0 < 1 / K),
    hT.eventually (eventually_gt_atTop (1 : ℝ))] with P hb hT1
  intro m hrange
  have hTpos : 0 < T P := by linarith
  have hlogTpos : 0 < Real.log (T P) := Real.log_pos hT1
  have hb' : Real.log (T P) ≤ (1 / K) * T P := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlogTpos, abs_of_pos hTpos] using hb
  have hmul := mul_le_mul_of_nonneg_left hb' hK.le
  have heq : K * ((1 / K) * T P) = T P := by field_simp [ne_of_gt hK]
  rw [heq] at hmul
  exact hrange.trans hmul

lemma mul_log_endpoint_le (P m : ℕ) (hP : 1 ≤ P) (hm : 1 ≤ m)
    (horder : (m : ℝ) ≤ Real.log (2 * (P : ℝ))) :
    (m : ℝ) * Real.log (2 * (X_plus P m : ℝ)) ≤
      2 * Real.log (2 * (P : ℝ)) := by
  have hminus : 0 < X_minus P m := X_minus_pos P m hP
  have hplus : 0 < X_plus P m := lt_of_lt_of_le hminus (X_minus_le_X_plus P m)
  have hplusR : (0 : ℝ) < (X_plus P m : ℝ) := by exact_mod_cast hplus
  have hlogpow : (m : ℝ) * Real.log (X_plus P m : ℝ) ≤
      Real.log (2 * (P : ℝ)) := by
    have h := Real.log_le_log (pow_pos hplusR m) (X_plus_pow_le P m hm)
    simpa only [Real.log_pow] using h
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have htwolog : (m : ℝ) * Real.log 2 ≤ Real.log (2 * (P : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ (m : ℝ) by positivity)
    nlinarith
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hplusR), mul_add]
  linarith

theorem eventually_mul_log_endpoint_le (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      (m : ℝ) * Real.log (2 * (X_plus P m : ℝ)) ≤
        2 * Real.log (2 * (P : ℝ)) := by
  filter_upwards [eventually_order_le_block_log K hK,
    eventually_ge_atTop (1 : ℕ)] with P horder hP
  intro m hm hrange
  exact mul_log_endpoint_le P m hP (by omega) (horder m hrange)

lemma X_plus_lt (P m : ℕ) (hP : 3 ≤ P) (hm : 2 ≤ m) : X_plus P m < P := by
  by_contra hnlt
  have hPX : P ≤ X_plus P m := by omega
  have hPR : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPXR : (P : ℝ) ≤ (X_plus P m : ℝ) := by exact_mod_cast hPX
  have hX1 : (1 : ℝ) ≤ (X_plus P m : ℝ) := by linarith
  have hsqle : (X_plus P m : ℝ) ^ 2 ≤ (X_plus P m : ℝ) ^ m :=
    pow_le_pow_right₀ hX1 hm
  have hupper := X_plus_pow_le P m (by omega)
  have hPP : (P : ℝ) ^ 2 ≤ (X_plus P m : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hPXR 2
  nlinarith

/-- A concrete simultaneous package for the finite factorial16 module. -/
theorem eventually_endpoint_estimates (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      (0 : ℝ) < (X_minus P m : ℝ) ∧
      (X_plus P m : ℝ) ^ (2 * m) /
        ((P : ℝ) * (X_minus P m : ℝ) ^ m) ≤ 8 ∧
      (m : ℝ) * Real.log (2 * (X_plus P m : ℝ)) ≤
        2 * Real.log (2 * (P : ℝ)) ∧ X_plus P m < P := by
  filter_upwards [eventually_endpoint_ratio_le_eight K hK,
    eventually_mul_log_endpoint_le K hK, eventually_ge_atTop (3 : ℕ)]
      with P hratio hlog hP
  intro m hm hrange
  have hx : (0 : ℝ) < (X_minus P m : ℝ) := by
    exact_mod_cast X_minus_pos P m (by omega)
  exact ⟨hx, hratio m hm hrange, hlog m hm hrange, X_plus_lt P m hP hm⟩

end IntervalSums.SharpFactorialAsymptotics
end


/-! ## FourMean -/
section
/-
The concrete base-4 modular mean, with exact floor endpoints.
The source definitions rhs2P/tailSetP come from sulmone/ai-research,
elliptic-interval-sums, commit a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9
(Apache-2.0).  The eligibility base is changed to 4 only after
proving the sharper normalized finite-sum bound.
-/


namespace IntervalSums.BaseFourTail

set_option autoImplicit false

noncomputable def normalizedModTerm
    (C P Xm Xp Lx : ℝ) (m : ℕ) : ℝ :=
  C * ((m : ℝ) * (4 : ℝ) ^ m * Xp ^ (2 * m) * Lx / P) /
    (Xm ^ m * (m.factorial : ℝ))

/-- The two endpoint/log bounds imply the factor 16 without extra m
or an exponential endpoint-ratio loss. -/
theorem normalizedModTerm_le
    (C P Xm Xp Lx L : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hP : 0 < P) (hXm : 0 < Xm)
    (hXp : 0 ≤ Xp) (hL : 0 ≤ L)
    (hratio : Xp ^ (2 * m) / (P * Xm ^ m) ≤ 8)
    (hlog : (m : ℝ) * Lx ≤ 2 * L) :
    normalizedModTerm C P Xm Xp Lx m ≤
      16 * C * L * weight m := by
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hXmPow : Xm ^ m ≠ 0 := by positivity
  have hratioNonneg : 0 ≤ Xp ^ (2 * m) / (P * Xm ^ m) := by positivity
  have hw : 0 ≤ C * weight m := mul_nonneg hC (show 0 ≤ weight m by unfold weight; positivity)
  have heq :
      normalizedModTerm C P Xm Xp Lx m =
        (C * weight m * ((m : ℝ) * Lx)) *
          (Xp ^ (2 * m) / (P * Xm ^ m)) := by
    unfold normalizedModTerm weight
    field_simp [ne_of_gt hP, hXmPow, hf]
  rw [heq]
  calc
    (C * weight m * ((m : ℝ) * Lx)) *
        (Xp ^ (2 * m) / (P * Xm ^ m))
      ≤ (C * weight m * (2 * L)) * 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog hw) hratio
          hratioNonneg (by positivity)
    _ = 16 * C * L * weight m := by ring

end IntervalSums.BaseFourTail

namespace IntervalSums.FourMean

open Filter Real
open scoped BigOperators Topology
open IntervalSums.SharpFactorialAsymptotics

set_option autoImplicit false
attribute [local instance] Classical.propDecidable

noncomputable def tailSetP (w K : ℝ) (P : ℕ) : Finset ℕ :=
  (Finset.Icc 2
      (Nat.floor (K * Real.log (Real.log (2 * (P : ℝ)))))).filter
    (fun m =>
      w * (4 : ℝ) ^ m * Real.log (2 * (P : ℝ)) ≤ (m.factorial : ℝ))

noncomputable def admissibleTailSet (v : ℕ → ℝ) (K : ℝ) (k : ℕ) : Finset ℕ :=
  tailSetP (v k) K (2 ^ k)

noncomputable def rhs2P (P m : ℕ) : ℝ :=
  (m : ℝ) * (4 : ℝ) ^ m * (X_plus P m : ℝ) ^ (2 * m) *
    Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)

noncomputable def rhs2 (k m : ℕ) : ℝ := rhs2P (2 ^ k) m

/-- Actual floor endpoints discharge both explicit normalization hypotheses. -/
lemma eventually_term2_uniform (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      C₀ * rhs2P P m /
          ((X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        16 * C₀ * Real.log (2 * (P : ℝ)) *
          BaseFourTail.weight m := by
  filter_upwards [eventually_endpoint_estimates K hK,
    eventually_ge_atTop (1 : ℕ)] with P hends hP1
  intro m hm hmK
  obtain ⟨hXm, hr, hl, -⟩ := hends m hm hmK
  have hPpos : (0 : ℝ) < (P : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hP1)
  have hL : 0 ≤ Real.log (2 * (P : ℝ)) := by
    apply Real.log_nonneg
    have hP1R : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
    linarith
  simpa only [BaseFourTail.normalizedModTerm, rhs2P] using
    BaseFourTail.normalizedModTerm_le C₀ (P : ℝ)
      (X_minus P m : ℝ) (X_plus P m : ℝ)
      (Real.log (2 * (X_plus P m : ℝ)))
      (Real.log (2 * (P : ℝ))) m hC₀ hPpos hXm (by positivity) hL hr hl

/-- The full modular mean over every eligible order is at most 32 C0/v.
There is no monotonicity assumption on v and no nonemptiness assumption on
its eligible-order set.  The concrete domain is the natural dyadic block. -/
lemma eventually_term2_sum_le (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs2 k m /
            ((X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) ≤
        32 * C₀ / v k := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      tendsto_natCast_atTop_atTop
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  filter_upwards [h2k.eventually (eventually_term2_uniform C₀ K hC₀ hK),
    hv.eventually (eventually_gt_atTop (Nat.factorial 7 : ℝ)),
    h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ)))]
      with k hunif hvlarge hT1
  let L : ℝ := Real.log (2 * ((2 ^ k : ℕ) : ℝ))
  have hL1 : 1 < L := hT1
  have hLpos : 0 < L := lt_trans zero_lt_one hL1
  have hvpos : 0 < v k :=
    lt_trans (by positivity : (0 : ℝ) < (Nat.factorial 7 : ℝ)) hvlarge
  have hlarge : (Nat.factorial 7 : ℝ) < v k * L := by
    have hmul := mul_le_mul_of_nonneg_left hL1.le hvpos.le
    nlinarith
  have hKLnn : 0 ≤ K * Real.log L := by
    have hlog : 0 < Real.log L := Real.log_pos hL1
    positivity
  have hpoint : ∀ m ∈ admissibleTailSet v K k,
      C₀ * rhs2 k m /
          ((X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        16 * C₀ * L * BaseFourTail.weight m := by
    intro m hm
    have hIcc : m ∈ Finset.Icc 2 (Nat.floor (K * Real.log L)) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log L) := (Finset.mem_Icc.mp hIcc).2
    have hmK : (m : ℝ) ≤ K * Real.log L := by
      have hfl : (m : ℝ) ≤ (Nat.floor (K * Real.log L) : ℝ) := by
        exact_mod_cast hmfloor
      exact hfl.trans (Nat.floor_le hKLnn)
    simpa only [rhs2, L] using hunif m hm2 hmK
  have htail : admissibleTailSet v K k =
      BaseFourTail.eligible (v k * L)
        (Nat.floor (K * Real.log L)) := by
    simp only [admissibleTailSet, tailSetP,
      BaseFourTail.eligible, L]
    congr 1
    funext m
    congr 1
    ring
  have hsumle : (∑ m ∈ admissibleTailSet v K k,
      BaseFourTail.weight m) ≤ 2 / (v k * L) := by
    rw [htail]
    exact BaseFourTail.eligible_sum_le (v k * L)
      (Nat.floor (K * Real.log L)) hlarge
  calc
    (∑ m ∈ admissibleTailSet v K k,
        C₀ * rhs2 k m /
          ((X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) ≤
        ∑ m ∈ admissibleTailSet v K k,
          16 * C₀ * L * BaseFourTail.weight m :=
      Finset.sum_le_sum hpoint
    _ = (16 * C₀ * L) * (∑ m ∈ admissibleTailSet v K k,
          BaseFourTail.weight m) := by rw [Finset.mul_sum]
    _ ≤ (16 * C₀ * L) * (2 / (v k * L)) :=
      mul_le_mul_of_nonneg_left hsumle (by positivity)
    _ = 32 * C₀ / v k := by
      field_simp [ne_of_gt hvpos, ne_of_gt hLpos]
      ring


end IntervalSums.FourMean
end


/-! ## FourBadFraction -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from sulmone/ai-research, elliptic-interval-sums, commit
-- a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9.  The immutable source snapshot is unchanged.
-- The new contribution here is the base-4 filtered tail and its integration.


namespace EllipticCoverage.M4Collisions4

open Filter Real Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Collisions

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

noncomputable def rhs2P (P m : ℕ) : ℝ :=
  (m : ℝ) * (4 : ℝ) ^ m * (M4Core.X_plus P m : ℝ) ^ (2 * m) *
    Real.log (2 * (M4Core.X_plus P m : ℝ)) / (P : ℝ)

noncomputable def rhs2 (k m : ℕ) : ℝ := rhs2P (2 ^ k) m

lemma rhs2_nonneg (k m : ℕ)
    (hX : 1 ≤ (M4Core.X_plus (2 ^ k) m : ℝ)) : 0 ≤ rhs2 k m := by
  unfold rhs2 rhs2P
  apply div_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · positivity
    · apply Real.log_nonneg
      nlinarith [hX]
  · positivity

def PropBound (A B : ℤ) (C₀ C_E' : ℝ) (P₀ : ℕ) : Prop :=
  ∀ (P r X : ℕ), P₀ ≤ P → 2 ≤ r → 1 ≤ X → X < P →
    let GoodP := (M3Final.dyadicBlock P).filter
      (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))
    0 < GoodP.card ∧
    (1 / (GoodP.card : ℝ)) *
      ∑ p ∈ GoodP.attach,
        (letI : Fact p.1.Prime :=
           ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
         ((M1CleanTransfer.oddMultZeroSumTuples
            (M4Core.dilatedIntervalPoints A B p.1 1 X)
            (M4Energy.pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
      C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
          Real.log (2 * (X : ℝ)) / (P : ℝ))

/-- Convert the abstract averaged bound into the `cnt`/`X_plus` language used by
the Markov step.  The hypothesis `hprop` is the (zeta-reduced) conclusion of
`prop_dyadic_oddMult_of_nonpaired`. -/
lemma prop_bound_cnt {A B : ℤ} {C₀ C_E' : ℝ} {P₀ : ℕ}
    (hprop : PropBound A B C₀ C_E' P₀)
    (k m : ℕ) (hP : P₀ ≤ 2 ^ k) (hm : 2 ≤ m)
    (hX1 : 1 ≤ M4Core.X_plus (2 ^ k) m) (hXP : M4Core.X_plus (2 ^ k) m < 2 ^ k) :
    (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)
      ≤ C₀ * (rhs1 C_E' k m + rhs2 k m) := by
  classical
  obtain ⟨-, hb⟩ := hprop (2 ^ k) m (M4Core.X_plus (2 ^ k) m) hP hm hX1 hXP
  simpa [dyadicGoodPrimes, cnt, cntOf, rhs1, rhs2, rhs1P, rhs2P] using hb

-- Source declaration: tailSetP
noncomputable def tailSetP (w K : ℝ) (P : ℕ) : Finset ℕ :=
  (Finset.Icc 2
      (Nat.floor (K * Real.log (Real.log (2 * (P : ℝ)))))).filter
    (fun m =>
      w * (4 : ℝ) ^ m * Real.log (2 * (P : ℝ)) ≤ (m.factorial : ℝ))


-- Source declaration: admissibleTailSet
noncomputable def admissibleTailSet (v : ℕ → ℝ) (K : ℝ) (k : ℕ) : Finset ℕ :=
  tailSetP (v k) K (2 ^ k)


-- Source declaration: deltaTail
noncomputable def deltaTail (C₀ C_E' : ℝ) (K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ admissibleTailSet v K k,
      C₀ * (rhs1 C_E' k m + rhs2 k m) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))
    + 1 / (k + 1)


-- Source declaration: badTailSet
noncomputable def badTailSet (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (δ : ℕ → ℝ)
    (k : ℕ) : Finset ℕ := by
  classical
  exact (dyadicGoodPrimes A B k).filter
    (fun p => ∃ m ∈ admissibleTailSet v K k,
      Real.sqrt (δ k) <
        (cnt A B k p m (xn p m) : ℝ) /
          ((xn p m : ℝ) ^ m * (m.factorial : ℝ)))


-- Source declaration: card_admissibleTailSet_le
lemma card_admissibleTailSet_le (v : ℕ → ℝ) (K : ℝ) (k : ℕ) :
    ((admissibleTailSet v K k).card : ℝ) ≤
      max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) := by
  unfold admissibleTailSet tailSetP
  calc (((Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).filter
        (fun m => v k * (4 : ℝ) ^ m * Real.log (2 * ((2 ^ k : ℕ) : ℝ)) ≤
          (m.factorial : ℝ))).card : ℝ)
      ≤ ((Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))))).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ ≤ max 0 (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        card_Icc_floor_le _


-- Source declaration: eventually_term1_sum_le
lemma eventually_term1_sum_le (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) (v : ℕ → ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs1 C_E' k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) ≤
        16 * C₀ * K * Real.exp (-(sTail K k) / 384) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  filter_upwards [h2k.eventually (eventually_term1_uniform C₀ C_E' K hC₀ hCE hK),
    h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ))),
    h2k.eventually (eventually_log_succ_le_exp_s K hK)] with k hunif hT1 hlog
  have hLLpos : 0 < Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := Real.log_pos hT1
  have hKLnn : 0 ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by positivity
  have hpoint : ∀ m ∈ admissibleTailSet v K k,
      C₀ * rhs1 C_E' k m /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        16 * C₀ * Real.exp (-(sTail K k) / 192) := by
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hIcc).2
    have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have hfl : (m : ℝ) ≤
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
        exact_mod_cast hmfloor
      have hle := Nat.floor_le hKLnn
      linarith
    have := hunif m hm2 hmK
    simpa [rhs1, T, sTail] using this
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((admissibleTailSet v K k).card : ℝ) ≤
      K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1) := by
    have hc := card_admissibleTailSet_le v K k
    rw [max_eq_right hKLnn] at hc
    nlinarith [hK, hc]
  have hcnonneg : 0 ≤ 16 * C₀ * Real.exp (-(sTail K k) / 192) := by positivity
  have step1 : ((admissibleTailSet v K k).card : ℝ) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) ≤
      (K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) :=
    mul_le_mul_of_nonneg_right hcard hcnonneg
  have hlog' : Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1 ≤
      Real.exp (sTail K k / 384) := by simpa [sTail] using hlog
  have hKE : K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1) ≤
      K * Real.exp (sTail K k / 384) :=
    mul_le_mul_of_nonneg_left hlog' hK.le
  have step2 : (K * (Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) + 1)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) ≤
      (K * Real.exp (sTail K k / 384)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) :=
    mul_le_mul_of_nonneg_right hKE hcnonneg
  have hcomb : (K * Real.exp (sTail K k / 384)) *
        (16 * C₀ * Real.exp (-(sTail K k) / 192)) =
      16 * C₀ * K * Real.exp (-(sTail K k) / 384) := by
    have hexpcomb : Real.exp (sTail K k / 384) * Real.exp (-(sTail K k) / 192) =
        Real.exp (-(sTail K k) / 384) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (K * Real.exp (sTail K k / 384)) *
          (16 * C₀ * Real.exp (-(sTail K k) / 192))
        = 16 * C₀ * K *
            (Real.exp (sTail K k / 384) * Real.exp (-(sTail K k) / 192)) := by ring
      _ = 16 * C₀ * K * Real.exp (-(sTail K k) / 384) := by rw [hexpcomb]
  exact hsum.trans (step1.trans (step2.trans hcomb.le))


-- Source declaration: eventually_term2_uniform
lemma eventually_term2_uniform (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
      C₀ * rhs2P P m /
          ((M4Core.X_minus P m : ℝ) ^ m * (m.factorial : ℝ)) ≤
        16 * C₀ * Real.log (2 * (P : ℝ)) *
          IntervalSums.BaseFourTail.weight m := by
  simpa only [rhs2P, M4Core.X_minus, M4Core.X_plus,
    IntervalSums.FourMean.rhs2P,
    IntervalSums.SharpFactorialAsymptotics.X_minus,
    IntervalSums.SharpFactorialAsymptotics.X_plus] using
    IntervalSums.FourMean.eventually_term2_uniform C₀ K hC₀ hK

-- Source declaration: eventually_term2_sum_le
lemma eventually_term2_sum_le (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 < K)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ k : ℕ in atTop,
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs2 k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) ≤
        32 * C₀ / v k := by
  simpa only [admissibleTailSet, tailSetP, rhs2, rhs2P,
    M4Core.X_minus, M4Core.X_plus,
    IntervalSums.FourMean.admissibleTailSet,
    IntervalSums.FourMean.tailSetP,
    IntervalSums.FourMean.rhs2,
    IntervalSums.FourMean.rhs2P,
    IntervalSums.SharpFactorialAsymptotics.X_minus,
    IntervalSums.SharpFactorialAsymptotics.X_plus] using
    IntervalSums.FourMean.eventually_term2_sum_le C₀ K hC₀ hK v hv

-- Source declaration: eventually_deltaTail_bound
lemma eventually_deltaTail_bound (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ k : ℕ in atTop,
      deltaTail C₀ C_E' K v k ≤
        16 * C₀ * K * Real.exp (-(sTail K k) / 384) + 32 * C₀ / v k + 1 / (k + 1) := by
  filter_upwards [eventually_term1_sum_le C₀ C_E' K hC₀ hCE hK v,
    eventually_term2_sum_le C₀ K hC₀ hK v hv] with k h1 h2
  unfold deltaTail
  have hsplit : (∑ m ∈ admissibleTailSet v K k,
        C₀ * (rhs1 C_E' k m + rhs2 k m) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) =
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs1 C_E' k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) +
      (∑ m ∈ admissibleTailSet v K k,
          C₀ * rhs2 k m /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_add, add_div]
  rw [hsplit]
  linarith


-- Source declaration: tendsto_deltaTail_zero
theorem tendsto_deltaTail_zero (C₀ C_E' K : ℝ) (hC₀ : 0 ≤ C₀) (hCE : 1 ≤ C_E')
    (hK : 0 < K) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    Tendsto (deltaTail C₀ C_E' K v) atTop (𝓝 0) := by
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  have hexp : Tendsto (fun k : ℕ => Real.exp (-(sTail K k) / 384)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun P : ℕ => Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 384))) atTop (𝓝 0) :=
      M4Core.tendsto_exp_neg_s_zero_const K hK 384 (by norm_num)
    have hcomp := Filter.Tendsto.comp hbase h2k
    simpa [sTail, Function.comp_def, neg_div] using hcomp
  have hinv : Tendsto (fun k : ℕ => 32 * C₀ / v k) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hv).const_mul (32 * C₀)
    simpa [div_eq_mul_inv, mul_comm] using this
  have hk1 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : Tendsto (fun k : ℕ =>
      16 * C₀ * K * Real.exp (-(sTail K k) / 384) + 32 * C₀ / v k + 1 / (k + 1))
      atTop (𝓝 0) := by
    have hA : Tendsto (fun k : ℕ => 16 * C₀ * K * Real.exp (-(sTail K k) / 384))
        atTop (𝓝 0) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (16 * C₀ * K)
    simpa [add_assoc] using (hA.add hinv).add hk1
  refine squeeze_zero' ?_ ?_ hbound
  · let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
    have hT : Tendsto T atTop atTop := by
      apply Real.tendsto_log_atTop.comp
      exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    filter_upwards [h2k.eventually (M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK),
      h2k.eventually (hT.eventually (eventually_gt_atTop (1 : ℝ)))] with k hq hT1
    have hKLnn : 0 ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have : 0 < Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := Real.log_pos hT1
      positivity
    unfold deltaTail
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro m hm
      have hIcc : m ∈ Finset.Icc 2
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
        (Finset.mem_filter.mp hm).1
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
      have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
        (Finset.mem_Icc.mp hIcc).2
      have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
        have hfl : (m : ℝ) ≤
            (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
          exact_mod_cast hmfloor
        have hle := Nat.floor_le hKLnn
        linarith
      have hxm : (1 : ℝ) ≤ (M4Core.X_minus (2 ^ k) m : ℝ) := by
        have := hq m hm2 hmK
        have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith [this, hm2']
      have hxp1 : (1 : ℝ) ≤ (M4Core.X_plus (2 ^ k) m : ℝ) := by
        have hle : (M4Core.X_minus (2 ^ k) m : ℝ) ≤ (M4Core.X_plus (2 ^ k) m : ℝ) := by
          exact_mod_cast X_minus_le_X_plus (2 ^ k) m
        linarith
      apply div_nonneg
      · exact mul_nonneg hC₀ (add_nonneg (rhs1_nonneg C_E' k m (le_trans zero_le_one hCE))
          (rhs2_nonneg k m hxp1))
      · positivity
    · positivity
  · filter_upwards [eventually_deltaTail_bound C₀ C_E' K hC₀ hCE hK v hv] with k hk
    exact hk


-- Source declaration: deltaTail_pos
lemma deltaTail_pos (C₀ C_E' K : ℝ) (v : ℕ → ℝ) (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E')
    (k : ℕ) : 0 < deltaTail C₀ C_E' K v k := by
  unfold deltaTail
  have hsum : 0 ≤ ∑ m ∈ admissibleTailSet v K k,
      C₀ * (rhs1 C_E' k m + rhs2 k m) /
        ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := by
    apply Finset.sum_nonneg
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 1 ≤ m := le_trans (by norm_num) (Finset.mem_Icc.mp hIcc).1
    apply div_nonneg
    · exact mul_nonneg (le_of_lt hC₀)
        (add_nonneg (rhs1_nonneg C_E' k m (le_trans zero_le_one hCE))
          (rhs2_nonneg k m (X_plus_mem_pos (P := 2 ^ k) (Nat.one_le_two_pow))))
    · exact mul_nonneg (pow_nonneg (by positivity) _) (by positivity)
  have hpos : 0 < (1 : ℝ) / (k + 1) := by positivity
  linarith


-- Source declaration: eventually_avg_le_deltaTail
lemma eventually_avg_le_deltaTail {A B : ℤ} {C₀ C_E' K : ℝ} {P₀ : ℕ}
    (hprop : PropBound A B C₀ C_E' P₀) (hK : 0 < K) (v : ℕ → ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (xn p.1 m) : ℝ) /
              ((xn p.1 m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ deltaTail C₀ C_E' K v k := by
  have h2k : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  filter_upwards [eventually_ge_atTop (max 2 P₀),
    h2k.eventually (M4Core.eventually_two_mul_add_one_le_quarter_X_minus K hK)]
    with k hk hq
  have hk2 : 2 ≤ k := le_trans (le_max_left 2 P₀) hk
  have hP0 : P₀ ≤ 2 ^ k :=
    le_trans (le_trans (le_max_right 2 P₀) hk) (Nat.lt_two_pow_self (n := k)).le
  have hXplus1 : ∀ m, (1 : ℕ) ≤ M4Core.X_plus (2 ^ k) m := fun m => by
    exact_mod_cast X_plus_mem_pos (P := 2 ^ k) Nat.one_le_two_pow
  have hxmpos_of : ∀ m ∈ admissibleTailSet v K k,
      (0 : ℝ) < (M4Core.X_minus (2 ^ k) m : ℝ) := by
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hmfloor : m ≤ Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      (Finset.mem_Icc.mp hIcc).2
    have hfloorpos : 0 < Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) :=
      lt_of_lt_of_le (by norm_num) (le_trans hm2 hmfloor)
    have ha1 : (1 : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) :=
      Nat.floor_pos.mp hfloorpos
    have hKLnn : (0 : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) :=
      le_trans zero_le_one ha1
    have hmK : (m : ℝ) ≤ K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))) := by
      have hfl : (m : ℝ) ≤
          (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ)))) : ℝ) := by
        exact_mod_cast hmfloor
      have hle := Nat.floor_le hKLnn
      linarith
    exact X_minus_pos_of_large (2 ^ k) m hm2 (hq m hm2 hmK)
  have hB : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (xn p.1 m) : ℝ) /
              ((xn p.1 m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro m hm
    exact term_div_le_plus (A := A) (B := B) (k := k) (p := p.1) (m := m)
      p.2 (hxmpos_of m hm)
  have hC : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
        ∑ p ∈ (dyadicGoodPrimes A B k).attach,
          (∑ m ∈ admissibleTailSet v K k,
            (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ ∑ m ∈ admissibleTailSet v K k,
          C₀ * (rhs1 C_E' k m + rhs2 k m) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hIcc : m ∈ Finset.Icc 2
        (Nat.floor (K * Real.log (Real.log (2 * ((2 ^ k : ℕ) : ℝ))))) :=
      (Finset.mem_filter.mp hm).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hDpos : (0 : ℝ) <
        (M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ) :=
      mul_pos (pow_pos (hxmpos_of m hm) m) (by exact_mod_cast Nat.factorial_pos m)
    have hPb := prop_bound_cnt (A := A) (B := B) (C₀ := C₀) (C_E' := C_E') (P₀ := P₀)
      hprop k m hP0 hm2 (hXplus1 m) (X_plus_lt_two_pow k m hk2 hm2)
    have hfac : (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            ((cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ))) =
        ((1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := by
      rw [← Finset.sum_div, mul_div_assoc]
    calc (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
          ∑ p ∈ (dyadicGoodPrimes A B k).attach,
            ((cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ) /
              ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)))
        = ((1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
            ∑ p ∈ (dyadicGoodPrimes A B k).attach,
              (cnt A B k p.1 m (M4Core.X_plus (2 ^ k) m) : ℝ)) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) := hfac
      _ ≤ (C₀ * (rhs1 C_E' k m + rhs2 k m)) /
            ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)) :=
          div_le_div_of_nonneg_right hPb (le_of_lt hDpos)
  have hD : (∑ m ∈ admissibleTailSet v K k,
        C₀ * (rhs1 C_E' k m + rhs2 k m) /
          ((M4Core.X_minus (2 ^ k) m : ℝ) ^ m * (m.factorial : ℝ)))
      ≤ deltaTail C₀ C_E' K v k := by
    unfold deltaTail
    have h1 : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
    linarith
  exact le_trans hB (le_trans hC hD)


-- Source declaration: markovN
noncomputable def markovN (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (k p : ℕ) : ℝ :=
  ∑ m ∈ admissibleTailSet v K k,
    (cnt A B k p m (xn p m) : ℝ) /
      ((xn p m : ℝ) ^ m * (m.factorial : ℝ))


-- Source declaration: markovAvg
noncomputable def markovAvg (A B : ℤ) (K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
    ∑ p ∈ (dyadicGoodPrimes A B k).attach, markovN A B K v k p.1


-- Source declaration: markovDelta
noncomputable def markovDelta (A B : ℤ) (C₀ C_E' K : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (markovAvg A B K v k) (deltaTail C₀ C_E' K v k)



lemma propBound_weaken {A B : ℤ} {C₀ C_E' : ℝ} {P₀ : ℕ}
    (hC₀ : 0 ≤ C₀) (hprop : PropBound A B C₀ C_E' P₀) :
    M4Collisions.PropBound A B C₀ C_E' P₀ := by
  intro P r X hP hr hX hXP
  obtain ⟨h1,h2⟩ := hprop P r X hP hr hX hXP
  refine ⟨h1,h2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC₀
  apply add_le_add_right
  have hlog : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by
    have : 1 ≤ (X : ℝ) := by exact_mod_cast hX
    linarith)
  gcongr
  norm_num

end EllipticCoverage.M4Collisions4
end


/-! ## FourPartial -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from sulmone/ai-research, elliptic-interval-sums, commit
-- a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9.  The immutable source snapshot is unchanged.
-- The new contribution here is the base-4 filtered tail and its integration.


namespace EllipticCoverage.M4Capstone4

open Filter Real Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Collisions
open EllipticCoverage.M4Capstone

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

-- Source declaration: tail_bad_fraction_tendsto
private lemma tail_bad_fraction_tendsto
    {A B : ℤ} {C₀ C_E' K : ℝ} {P₀ : ℕ} {v : ℕ → ℝ}
    (hprop : M4Collisions4.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K)
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k =>
        ((M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card : ℝ) /
          ((dyadicGoodPrimes A B k).card : ℝ)) atTop (nhds 0) := by
  have hv' : Tendsto (vBlock v) atTop atTop := vBlock_tendsto hv
  have hN : ∀ k p, 0 ≤ M4Collisions4.markovN A B K (vBlock v) k p := by
    intro k p
    unfold M4Collisions4.markovN
    apply Finset.sum_nonneg
    intro m hm
    exact div_nonneg (cnt_nonneg A B k p m (xn p m))
      (mul_nonneg (by positivity)
        (show (0 : ℝ) < (m.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos m).le)
  have hδpos : ∀ k, 0 < M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k := by
    intro k
    exact lt_of_lt_of_le (M4Collisions4.deltaTail_pos C₀ C_E' K (vBlock v) hC₀ hCE k)
      (le_max_right _ _)
  have havg : ∀ k, (1 / ((dyadicGoodPrimes A B k).card : ℝ)) *
      ∑ p ∈ (dyadicGoodPrimes A B k).attach,
        M4Collisions4.markovN A B K (vBlock v) k p ≤ M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k := by
    intro k
    exact le_max_left _ _
  have hbase : Tendsto (fun k => Real.sqrt (M4Collisions4.deltaTail C₀ C_E' K (vBlock v) k)) atTop (nhds 0) := by
    have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (M4Collisions4.tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK (vBlock v) hv')
    simpa [Function.comp_def, Real.sqrt_zero] using hc
  have heq : (fun k => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k)) =ᶠ[atTop]
      (fun k => Real.sqrt (M4Collisions4.deltaTail C₀ C_E' K (vBlock v) k)) := by
    filter_upwards [M4Collisions4.eventually_avg_le_deltaTail hprop hK (vBlock v)] with k hk
    congr 1
    unfold M4Collisions4.markovDelta
    exact max_eq_right hk
  have hδ0 : Tendsto (fun k => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k))
      atTop (nhds 0) := Filter.Tendsto.congr' heq.symm hbase
  have hmarkov := tendsto_real_bad_fraction_of_markov
    (fun k => dyadicGoodPrimes A B k)
    (fun k p => M4Collisions4.markovN A B K (vBlock v) k p)
    (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) hN hδpos havg hδ0
  have hcardle : ∀ k, (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card ≤
      (((dyadicGoodPrimes A B k).filter
        (fun p => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) <
          M4Collisions4.markovN A B K (vBlock v) k p))).card := by
    intro k
    have hbs : M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k =
        (dyadicGoodPrimes A B k).filter
          (fun p => ∃ m ∈ M4Collisions4.admissibleTailSet (vBlock v) K k,
            Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) <
              (cnt A B k p m (xn p m) : ℝ) /
                ((xn p m : ℝ) ^ m * (m.factorial : ℝ))) := rfl
    rw [hbs]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpG, m, hmA, hgt⟩ := hp
    refine ⟨hpG, ?_⟩
    have hnonneg : ∀ i ∈ M4Collisions4.admissibleTailSet (vBlock v) K k,
        0 ≤ (cnt A B k p i (xn p i) : ℝ) /
            ((xn p i : ℝ) ^ i * (i.factorial : ℝ)) := by
      intro i hi
      exact div_nonneg (cnt_nonneg A B k p i (xn p i))
        (mul_nonneg (by positivity)
          (show (0 : ℝ) < (i.factorial : ℝ) from by exact_mod_cast Nat.factorial_pos i).le)
    exact lt_of_lt_of_le hgt
      (by simpa [M4Collisions4.markovN] using Finset.single_le_sum hnonneg hmA)
  have hbad_nonneg : ∀ k,
      (0 : ℝ) ≤ (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card /
        ((dyadicGoodPrimes A B k).card : ℝ) := fun k => by positivity
  have hbad_le : ∀ᶠ k : ℕ in atTop,
      (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card /
          ((dyadicGoodPrimes A B k).card : ℝ) ≤
        (((dyadicGoodPrimes A B k).filter
          (fun p => Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) <
            M4Collisions4.markovN A B K (vBlock v) k p))).card /
          ((dyadicGoodPrimes A B k).card : ℝ) :=
    Filter.Eventually.of_forall (fun k =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcardle k) (by positivity))
  exact squeeze_zero' (Filter.Eventually.of_forall hbad_nonneg) hbad_le
    (by simpa using hmarkov)


-- Source declaration: ETail
noncomputable def ETail (A B : ℤ) (K C₀ C_E' : ℝ) (v : ℕ → ℝ) : Set ℕ :=
  {p | ¬ M4Core.IsGoodPrime A B p} ∪
    {p | ∃ k, p ∈ M4Collisions4.badTailSet A B K (vBlock v)
      (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k}


-- Source declaration: mem_ETail
lemma mem_ETail {A B : ℤ} {K C₀ C_E' : ℝ} {v : ℕ → ℝ} {p : ℕ} :
    p ∈ ETail A B K C₀ C_E' v ↔
      ¬ M4Core.IsGoodPrime A B p ∨
        ∃ k, p ∈ M4Collisions4.badTailSet A B K (vBlock v)
          (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k := Iff.rfl


-- Source declaration: eventually_dyadicBadFinset_ETail_subset
lemma eventually_dyadicBadFinset_ETail_subset {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {K C₀ C_E' : ℝ} {v : ℕ → ℝ} :
    ∀ᶠ k : ℕ in atTop,
      M4Size.dyadicBadFinset (ETail A B K C₀ C_E' v) k ⊆
        M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k := by
  filter_upwards [eventually_dyadicGoodPrimes_eq A B hΔ] with k heq
  intro p hp
  rw [M4Size.dyadicBadFinset, Finset.mem_filter] at hp
  obtain ⟨hpblock, hpE⟩ := hp
  rw [mem_ETail] at hpE
  rcases hpE with hbad | ⟨j, hj⟩
  · exfalso
    apply hbad
    have hmemG : p ∈ dyadicGoodPrimes A B k := by rw [heq]; exact hpblock
    exact (Finset.mem_filter.mp hmemG).2.1
  · have hpdg : p ∈ dyadicGoodPrimes A B j := (Finset.mem_filter.mp hj).1
    have hpj : p ∈ M3Final.dyadicBlock (2 ^ j) := (Finset.mem_filter.mp hpdg).1
    have hjk : j = k := dyadicBlock_index_unique hpj hpblock
    simpa [hjk] using hj


-- Source declaration: tendsto_blockBadCount_ETail_ratio
lemma tendsto_blockBadCount_ETail_ratio {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {C₀ C_E' K : ℝ} {P₀ : ℕ} {v : ℕ → ℝ}
    (hprop : M4Collisions4.PropBound A B C₀ C_E' P₀)
    (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (hK : 0 < K)
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k =>
        (M3DensityAssembly.blockBadCount (ETail A B K C₀ C_E' v) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ)) atTop (nhds 0) := by
  have hlim := tail_bad_fraction_tendsto hprop hC₀ hCE hK hv
  have hcard : ∀ᶠ k : ℕ in atTop,
      M3DensityAssembly.blockBadCount (ETail A B K C₀ C_E' v) k ≤
        (M4Collisions4.badTailSet A B K (vBlock v) (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k).card := by
    filter_upwards [eventually_dyadicBadFinset_ETail_subset (A := A) (B := B) hΔ
      (K := K) (C₀ := C₀) (C_E' := C_E') (v := v), eventually_ge_atTop (1 : ℕ)]
      with k hsub hk1
    exact le_trans (M4Size.blockBadCount_le_dyadicBadFinset _ k hk1)
      (Finset.card_le_card hsub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with k
    positivity
  · filter_upwards [hcard, eventually_blockPrimeCount_eq_dyadicGoodPrimes (A := A) (B := B) hΔ]
      with k hcardk hden
    rw [hden]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcardk) (by positivity)


-- Source declaration: oddMult_ratio_le_of_tail
lemma oddMult_ratio_le_of_tail
    {A B : ℤ} {K C₀ C_E' : ℝ} {v : ℕ → ℝ} {p m k : ℕ} [Fact p.Prime]
    {ε : ℝ}
    (hpG : p ∈ M4Collisions.dyadicGoodPrimes A B k)
    (hk2 : 2 ≤ k) (hm2 : 2 ≤ m)
    (hmA : m ∈ M4Collisions4.admissibleTailSet (vBlock v) K k)
    (hnotBad : p ∉ M4Collisions4.badTailSet A B K (vBlock v)
      (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k)
    (hpLow : p ≤ 2 * 2 ^ k)
    (hδsmall : Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) ≤ ε / 16)
    (hXp2F : (((M4Collisions.xn p m : ℝ) /
      ((M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card : ℝ)) ^ m) ≤ 2)
    (hF4 : 4 ≤ (M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card)
    (hXp8 : 8 ≤ M4Collisions.xn p m) :
    ((M1CleanTransfer.oddMultZeroSumTuples
        (M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m))
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
          (X := M4Collisions.xn p m)) m).card : ℝ) /
      (((M4Core.dilatedIntervalPoints A B p 1 (M4Collisions.xn p m)).card : ℝ) ^ m *
        (m.factorial : ℝ)) ≤ ε / 8 := by
  classical
  set Xp : ℕ := M4Collisions.xn p m with hXpdef
  set F := M4Core.dilatedIntervalPoints A B p 1 Xp with hFdef
  set δ : ℝ := M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k with hδdef
  have hle : ¬ Real.sqrt δ <
      (M4Collisions.cnt A B k p m Xp : ℝ) / ((Xp : ℝ) ^ m * (m.factorial : ℝ)) := by
    intro hlt
    apply hnotBad
    rw [M4Collisions4.badTailSet, Finset.mem_filter]
    exact ⟨hpG, m, hmA, hlt⟩
  have hbound : (M4Collisions.cnt A B k p m Xp : ℝ) /
      ((Xp : ℝ) ^ m * (m.factorial : ℝ)) ≤ Real.sqrt δ := le_of_not_gt hle
  have hcnt : M4Collisions.cnt A B k p m Xp =
      M4Collisions.cntOf A B k p m Xp hpG :=
    M4Collisions.cnt_of_mem hpG
  have hcntOf : M4Collisions.cntOf A B k p m Xp hpG =
      (M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
          (X := M4Core.X_plus (2 ^ k) m)) m).card := by
    unfold M4Collisions.cntOf
    rfl
  have hpblock : p ∈ M3Final.dyadicBlock (2 ^ k) :=
    (Finset.mem_filter.mp hpG).1
  have hpk_le : 2 ^ k ≤ p := (M3Final.mem_dyadicBlock.mp hpblock).1
  have hXX : Xp ≤ M4Core.X_plus (2 ^ k) m :=
    X_minus_le_X_plus hpLow (by omega)
  have hXp : M4Core.X_plus (2 ^ k) m < p :=
    lt_of_lt_of_le (M4Collisions.X_plus_lt_two_pow k m hk2 hm2) hpk_le
  have hcongr := oddMultZeroSumTuples_congr
    (F := F) (x := M4Energy.pointX (A := A) (B := B) (p := p) (u := 1)
      (X := M4Core.X_plus (2 ^ k) m))
    (y := M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp))
    (fun P hP => pointX_congr (A := A) (B := B) (p := p) (u := 1)
      (X := Xp) (X' := M4Core.X_plus (2 ^ k) m) hXX hXp P hP) m
  have hcntEq : (M4Collisions.cnt A B k p m Xp : ℝ) =
      ((M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) m).card : ℝ) := by
    rw [hcnt, hcntOf, hcongr]
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by
    have : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF4
    linarith
  have hXp8' : 8 ≤ Xp := by simpa [hXpdef] using hXp8
  have hXp0 : (0 : ℝ) < (Xp : ℝ) := by
    have : 0 < Xp := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hfacpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hkey : ((M1CleanTransfer.oddMultZeroSumTuples F
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) m).card : ℝ) /
      ((F.card : ℝ) ^ m * (m.factorial : ℝ)) =
      ((M4Collisions.cnt A B k p m Xp : ℝ) /
        ((Xp : ℝ) ^ m * (m.factorial : ℝ))) *
      ((Xp : ℝ) / (F.card : ℝ)) ^ m := by
    rw [← hcntEq]
    field_simp [ne_of_gt hFpos, (pow_pos hXp0 m).ne', ne_of_gt hfacpos]
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt hFpos)]
  rw [hkey]
  have hnf : 0 ≤ (M4Collisions.cnt A B k p m Xp : ℝ) /
      ((Xp : ℝ) ^ m * (m.factorial : ℝ)) := by positivity
  calc ((M4Collisions.cnt A B k p m Xp : ℝ) /
        ((Xp : ℝ) ^ m * (m.factorial : ℝ))) *
        ((Xp : ℝ) / (F.card : ℝ)) ^ m
      ≤ Real.sqrt δ * 2 := by
        apply mul_le_mul hbound hXp2F
        · positivity
        · positivity
    _ ≤ ε / 8 := by
        have := hδsmall
        linarith



end EllipticCoverage.M4Capstone4
end


/-! ## FourCapstone -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from sulmone/ai-research, elliptic-interval-sums, commit
-- a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9.  The immutable source snapshot is unchanged.
-- The new contribution here is the base-4 filtered tail and its integration.


namespace EllipticCoverage.M4Capstone4

open Filter Real Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Collisions
open EllipticCoverage.M4Capstone

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

theorem theorem_factorial_of_propBound_good_primes (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (C₀ C_E' : ℝ) (hC₀ : 0 < C₀) (hCE : 1 ≤ C_E') (P₀ : ℕ)
    (hprop : M4Collisions4.PropBound A B C₀ C_E' P₀)
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ p ∈ S, M4Core.IsGoodPrime A B p) ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          v p * (4 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          |(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F m ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m) ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          let r := m - 1
          |(((Composition.mF F r).card : ℝ) / ((F.card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F r ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F r)) := by
  classical
  have hprev := M4Collisions4.propBound_weaken hC₀.le hprop
  obtain ⟨C_size, hCpos, hfreqSize⟩ :=
    M4Size.dyadic_size_mesh_bad_fraction A B hΔ K 0 hK le_rfl
  let S : Set ℕ :=
    (M4Size.sizeBadSet A B K 0 C_size)ᶜ ∩
      (ETail A B K C₀ C_E' v)ᶜ ∩ (EPrev A B K C₀ C_E')ᶜ
  have hdSize : M3DensityAssembly.HasPrimeDensityOne
      (M4Size.sizeBadSet A B K 0 C_size)ᶜ :=
    M3Final.density_one_from_dyadic_energy_unconditional _ hfreqSize
  have hdTail : M3DensityAssembly.HasPrimeDensityOne
      (ETail A B K C₀ C_E' v)ᶜ :=
    M3Final.density_one_from_dyadic_energy_unconditional _
      (tendsto_blockBadCount_ETail_ratio hΔ hprop hC₀ hCE hK hv)
  have hdPrev : M3DensityAssembly.HasPrimeDensityOne
      (EPrev A B K C₀ C_E')ᶜ :=
    M3Final.density_one_from_dyadic_energy_unconditional _
      (tendsto_blockBadCount_EPrev_ratio hΔ hprev hC₀ hCE hK)
  have hdS : M3DensityAssembly.HasPrimeDensityOne S := by
    dsimp [S]
    exact M3DensityAssembly.hasPrimeDensityOne_inter
      (M3DensityAssembly.hasPrimeDensityOne_inter hdSize hdTail) hdPrev
  have hSgood : ∀ p ∈ S, M4Core.IsGoodPrime A B p := by
    intro p hpS
    exact (good_and_size_of_not_mem_sizeBadSet hpS.1.1).1
  refine ⟨S, hdS, hSgood, ?_⟩
  intro η hη
  let ε : ℝ := min (η / 8) (1 / 4)
  have hε0 : 0 < ε := by
    dsimp [ε]
    apply lt_min
    · positivity
    · norm_num
  have hε1 : ε ≤ 1 / 4 := by
    dsimp [ε]
    exact min_le_right _ _
  have hεη : ε ≤ η / 8 := by
    dsimp [ε]
    exact min_le_left _ _
  have hlogT : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hKlog : ∀ᶠ p : ℕ in atTop,
      2 ≤ K * Real.log (Real.log (p : ℝ)) :=
    (Tendsto.const_mul_atTop hK hlogT).eventually (eventually_ge_atTop 2)
  have hAn := eventually_analytic_estimates (K := K) (ε := ε) hK hε0 hε1
  have hδmAll := eventually_mul_inv_log_sq_le (K := K) hK
    (C := 2 * C_size) (ε := Real.log 2 / 2) (by positivity) (by positivity)
  have hX8e := M4Core.eventually_Sixteen_pow_le_X_minus K hK
  have hfloorE := eventually_floor_rpow_pow_ratio (K := K) (ε := ε) hK hε0
  have hNatE := eventually_nat_pow_ratio_of_size (K := K) (C_size := C_size)
    hK hCpos.le hε0 hε1
  have hAvgTail := M4Collisions4.eventually_avg_le_deltaTail hprop hK (vBlock v)
  have hDeltaTail := M4Collisions4.tendsto_deltaTail_zero C₀ C_E' K hC₀.le hCE hK
    (vBlock v) (vBlock_tendsto hv)
  have hMaxTailK : ∀ᶠ k : ℕ in atTop,
      M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k ≤ (ε / 16) ^ 2 := by
    filter_upwards [hAvgTail,
      hDeltaTail.eventually (Iic_mem_nhds (show 0 < (ε / 16) ^ 2 by positivity))]
      with k h1 h2
    unfold M4Collisions4.markovDelta
    exact max_le (le_trans h1 h2) h2
  have hSqrtTailK : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k) ≤ ε / 16 := by
    filter_upwards [hMaxTailK] with k hk
    calc Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v) k)
        ≤ Real.sqrt ((ε / 16) ^ 2) := Real.sqrt_le_sqrt hk
      _ = ε / 16 := Real.sqrt_sq (by positivity)
  have hSqrtTail : ∀ᶠ p : ℕ in atTop,
      Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)
        (Nat.log2 (p - 1))) ≤ ε / 16 :=
    tendsto_log2_pred_atTop.eventually hSqrtTailK
  have hAvgPrev := M4Collisions.eventually_avgPrev_le_deltaTailPrev hprev hK
  have hDeltaPrev := M4Collisions.tendsto_deltaTailPrev_zero C₀ C_E' K hC₀.le hCE hK
  have hMaxPrevK : ∀ᶠ k : ℕ in atTop,
      M4Collisions.markovDeltaPrev A B C₀ C_E' K k ≤ (ε / 16) ^ 2 := by
    filter_upwards [hAvgPrev,
      hDeltaPrev.eventually (Iic_mem_nhds (show 0 < (ε / 16) ^ 2 by positivity))]
      with k h1 h2
    unfold M4Collisions.markovDeltaPrev
    exact max_le (le_trans h1 h2) h2
  have hSqrtPrevK : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K k) ≤ ε / 16 := by
    filter_upwards [hMaxPrevK] with k hk
    calc Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K k)
        ≤ Real.sqrt ((ε / 16) ^ 2) := Real.sqrt_le_sqrt hk
      _ = ε / 16 := Real.sqrt_sq (by positivity)
  have hSqrtPrev : ∀ᶠ p : ℕ in atTop,
      Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K
        (Nat.log2 (p - 1))) ≤ ε / 16 :=
    tendsto_log2_pred_atTop.eventually hSqrtPrevK
  have hAll : ∀ᶠ p : ℕ in atTop,
      3 ≤ p ∧ 2 ≤ Nat.log2 (p - 1) ∧
      2 ≤ K * Real.log (Real.log (p : ℝ)) ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) →
        1 ≤ Real.log (2 * (p : ℝ)) ∧
        16 * K ^ 2 / ε * Real.log (2 * (p : ℝ)) ^ 2 ≤ (M4Core.X_minus p m : ℝ) ∧
        8 * K * Real.log (2 * (p : ℝ)) ^ 2 ≤ (M4Core.X_minus p m : ℝ) ∧
        Real.exp (8 * (m : ℝ) * Real.log (m : ℝ)) / (M4Core.X_minus p m : ℝ) ≤ ε / 16) ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        (m : ℝ) * (2 * C_size) / (Real.log (p : ℝ)) ^ 2 ≤ Real.log 2 / 2) ∧
      Real.sqrt (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)
        (Nat.log2 (p - 1))) ≤ ε / 16 ∧
      Real.sqrt (M4Collisions.markovDeltaPrev A B C₀ C_E' K
        (Nat.log2 (p - 1))) ≤ ε / 16 ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) →
        (16 : ℝ) ^ (m + 1) ≤ (M4Core.X_minus p m : ℝ)) ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        |(((Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ m) / (p : ℝ) - 1)| ≤ ε) ∧
      (∀ (N X m : ℕ), 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        4 ≤ X →
        |(N : ℝ) - (X : ℝ)| ≤ C_size * (X : ℝ) / (Real.log (p : ℝ)) ^ 2 →
        |((X : ℝ) ^ m) / (p : ℝ) - 1| ≤ ε →
        |((N : ℝ) ^ m) / (p : ℝ) - 1| ≤ 4 * ε) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ),
      tendsto_log2_pred_atTop.eventually (eventually_ge_atTop (2 : ℕ)),
      hAn, hKlog, hδmAll, hSqrtTail, hSqrtPrev, hX8e, hfloorE, hNatE]
      with p hp3 hk2 hAnp hKlogp hδmp hSqrtTailp hSqrtPrevp hX8p hfloorp hNatp
    exact ⟨hp3, hk2, hKlogp, hAnp, hδmp, hSqrtTailp, hSqrtPrevp, hX8p, hfloorp, hNatp⟩
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.1 hAll
  refine ⟨max P₁ 3, ?_⟩
  intro p hpS hPge hp
  have hPge1 : P₁ ≤ p := le_trans (le_max_left _ _) hPge
  obtain ⟨hp3, hk2, hKlogp, hAnp, hδmp, hSqrtTailp, hSqrtPrevp, hX8p, hfloorp, hNatp⟩ :=
    hP₁ p hPge1
  letI : Fact p.Prime := hp
  dsimp [S] at hpS
  simp only [Set.mem_inter_iff, Set.mem_compl_iff] at hpS
  obtain ⟨⟨hpSize, hpTail⟩, hpPrev⟩ := hpS
  obtain ⟨hgood, hbound⟩ := good_and_size_of_not_mem_sizeBadSet hpSize
  have hnotdvd : ¬ ((p : ℤ) ∣ 1) := by
    intro hdvd
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by
      exact_mod_cast (le_trans (by norm_num : 2 ≤ 3) (le_of_lt hgood.2.1))
    omega
  have hmemBlock : p ∈ M3Final.dyadicBlock (2 ^ Nat.log2 (p - 1)) :=
    mem_dyadicBlock_of_log2 hp (le_of_lt hgood.2.1)
  have hpG : p ∈ M4Collisions.dyadicGoodPrimes A B (Nat.log2 (p - 1)) := by
    rw [M4Collisions.dyadicGoodPrimes, Finset.mem_filter]
    exact ⟨hmemBlock, hgood, hnotdvd⟩
  have hpk_le : 2 ^ Nat.log2 (p - 1) ≤ p :=
    (M3Final.mem_dyadicBlock.mp hmemBlock).1
  have hpk_lt : 2 ^ Nat.log2 (p - 1) < p :=
    two_pow_lt_of_mem_dyadicBlock hp (le_of_lt hgood.2.1) hmemBlock
  have hpLow : p ≤ 2 * 2 ^ Nat.log2 (p - 1) := by
    have := (M3Final.mem_dyadicBlock.mp hmemBlock).2.1
    omega
  have hpIoc : p ∈ Finset.Ioc (2 ^ Nat.log2 (p - 1))
      (2 ^ (Nat.log2 (p - 1) + 1)) := by
    rw [Finset.mem_Ioc, pow_succ]
    exact ⟨hpk_lt, by simpa [Nat.mul_comm] using hpLow⟩
  have hvle : vBlock v (Nat.log2 (p - 1)) ≤ v p := vBlock_le hpIoc
  have hloglog2k : Real.log (Real.log (p : ℝ)) ≤
      Real.log (Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ))) :=
    log_log_le_log_log_two_pow (le_of_lt hgood.2.1) hpLow
  have hlog_le : Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) ≤
      Real.log (2 * (p : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have : (2 * 2 ^ Nat.log2 (p - 1) : ℕ) ≤ 2 * p :=
      Nat.mul_le_mul_left 2 hpk_le
    exact_mod_cast this
  have hTailNotBad : ∀ k : ℕ, p ∉ M4Collisions4.badTailSet A B K (vBlock v)
      (M4Collisions4.markovDelta A B C₀ C_E' K (vBlock v)) k := by
    intro k hmem
    exact hpTail ((mem_ETail).mpr (Or.inr ⟨k, hmem⟩))
  have hPrevNotBad : ∀ k : ℕ, p ∉ M4Collisions.badPrevSet A B K
      (M4Collisions.markovDeltaPrev A B C₀ C_E' K) k := by
    intro k hmem
    exact hpPrev ((mem_EPrev).mpr (Or.inr ⟨k, hmem⟩))
  have hRange2p : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
      (m : ℝ) ≤ K * Real.log (Real.log (2 * (p : ℝ))) := by
    intro m hm2 hRange
    exact le_trans hRange
      (mul_le_mul_of_nonneg_left (log_log_le_log_log_two_mul (le_of_lt hgood.2.1))
        (le_of_lt hK))
  refine ⟨hgood, ?_, ?_⟩
  · intro m hm2 hRange hfact
    dsimp only
    set Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) with hXpdef
    set F : Finset (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point :=
      M4Core.dilatedIntervalPoints A B p 1 Xp with hFdef
    have hRange2 := hRange2p m hm2 hRange
    have hAnm := hAnp m hm2 hRange2
    have hX8m : 8 ≤ M4Core.X_minus p m := by
      have h16 := hX8p m hm2 hRange2
      have h16' : (16 : ℝ) ^ 3 ≤ (M4Core.X_minus p m : ℝ) := by
        calc (16 : ℝ) ^ 3 ≤ (16 : ℝ) ^ (m + 1) := by
              apply pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (M4Core.X_minus p m : ℝ) := h16
      have h8R : (8 : ℝ) ≤ (M4Core.X_minus p m : ℝ) := by
        norm_num at h16' ⊢
        linarith
      exact_mod_cast h8R
    have hδ2 : C_size / (Real.log (p : ℝ)) ^ 2 ≤ 1 / 2 := by
      have hlogp : 0 < Real.log (p : ℝ) := by
        exact Real.log_pos (by exact_mod_cast (show 1 < p by omega))
      have h2 := hδmp 2 (by norm_num) hKlogp
      have h4 : 4 * (C_size / (Real.log (p : ℝ)) ^ 2) ≤ Real.log 2 / 2 := by
        calc 4 * (C_size / (Real.log (p : ℝ)) ^ 2)
            = (2 : ℝ) * (2 * C_size) / (Real.log (p : ℝ)) ^ 2 := by ring
          _ ≤ Real.log 2 / 2 := h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hd : C_size / (Real.log (p : ℝ)) ^ 2 ≤ (Real.log 2 / 2) / 4 := by linarith
      linarith
    obtain ⟨hFge0, hFle0, hF40⟩ :=
      per_prime_card_bounds_of_size hp hpSize hm2 hRange hX8m hδ2
    have hFge : (1 / 2 : ℝ) * (Xp : ℝ) ≤ (F.card : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFge0
    have hFle : (F.card : ℝ) ≤ 2 * (Xp : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFle0
    have hF4 : 4 ≤ F.card := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hF40
    have hXp0 : 0 < Xp := by
      have : 8 ≤ Xp := by simpa [hXpdef, M4Core.X_minus] using hX8m
      omega
    have hXp_lt : Xp < p := by
      simpa [hXpdef, M4Core.X_minus] using X_minus_lt_self (le_trans (by norm_num) (le_of_lt hgood.2.1)) hm2
    have hsize : |(F.card : ℝ) - (Xp : ℝ)| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      have := hbound hp m 1 hm2 hRange (by norm_num) (by simp)
      simpa [hFdef, hXpdef, M4Core.X_minus] using this
    have hXp2F : ((Xp : ℝ) / (F.card : ℝ)) ^ m ≤ 2 :=
      pow_X_div_card_le_two hCpos.le hXp0 hsize hδ2 (hδmp m hm2 hRange) (by omega)
    have hXp8 : 8 ≤ Xp := by
      simpa [hXpdef, M4Core.X_minus] using hX8m
    have hmA : m ∈ M4Collisions4.admissibleTailSet (vBlock v) K (Nat.log2 (p - 1)) := by
      -- membership in the admissible tail set
      rw [M4Collisions4.admissibleTailSet, M4Collisions4.tailSetP, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨hm2, Nat.le_floor ?_⟩
        have := mul_le_mul_of_nonneg_left hloglog2k (le_of_lt hK)
        linarith [hRange]
      · by_cases hvb : 0 < vBlock v (Nat.log2 (p - 1))
        · have hvp_nonneg : 0 ≤ v p := le_trans (le_of_lt hvb) hvle
          have hlog2p : 0 < Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by
            apply Real.log_pos
            have : (1 : ℕ) < 2 * 2 ^ Nat.log2 (p - 1) := by
              have h2k : 0 < 2 ^ Nat.log2 (p - 1) := by positivity
              nlinarith
            exact_mod_cast this
          calc vBlock v (Nat.log2 (p - 1)) * (4 : ℝ) ^ m *
                Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ))
              = (vBlock v (Nat.log2 (p - 1)) * (4 : ℝ) ^ m) *
                  Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by ring
            _ ≤ (v p * (4 : ℝ) ^ m) * Real.log (2 * (p : ℝ)) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_right hvle (by positivity)
                · exact hlog_le
                · exact le_of_lt hlog2p
                · exact mul_nonneg hvp_nonneg (by positivity)
            _ = v p * (4 : ℝ) ^ m * Real.log (2 * (p : ℝ)) := by ring
            _ ≤ (m.factorial : ℝ) := hfact
        · have hvb_nonpos : vBlock v (Nat.log2 (p - 1)) ≤ 0 := le_of_not_gt hvb
          have hlogpos : 0 < Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) := by
            apply Real.log_pos
            have : (1 : ℕ) < 2 * 2 ^ Nat.log2 (p - 1) := by
              have h2k : 0 < 2 ^ Nat.log2 (p - 1) := by positivity
              nlinarith
            exact_mod_cast this
          have hnonpos : vBlock v (Nat.log2 (p - 1)) * (4 : ℝ) ^ m *
              Real.log (2 * ((2 ^ Nat.log2 (p - 1) : ℕ) : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hvb_nonpos (by positivity))
              (le_of_lt hlogpos)
          have hfacpos : (0 : ℝ) < (m.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos m
          linarith
    have hOdd := oddMult_ratio_le_of_tail (A := A) (B := B) (K := K) (C₀ := C₀)
      (C_E' := C_E') (v := v) (p := p) (m := m) (k := Nat.log2 (p - 1))
      (ε := ε) hpG hk2 hm2 hmA (hTailNotBad _) hpLow hSqrtTailp hXp2F hF4 hXp8
    obtain ⟨hSym, hrle, hTor⟩ := per_prime_analytic_estimates (A := A) (B := B)
      (p := p) (m := m) (K := K) (ε := ε) hK hε0 hAnm.1 hRange2 hm2
      hFge hAnm.2.1 hAnm.2.2.1 hAnm.2.2.2
    have hSym' : ((m : ℝ) ^ 2) / (F.card : ℝ) ≤ ε / 8 := by
      simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hSym
    have hrle' : m ≤ F.card / 4 := by
      have hreal : (m : ℝ) ≤ (F.card : ℝ) / 4 := by
        simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hrle
      have hfl : m ≤ ⌊(F.card : ℝ) / 4⌋₊ := Nat.le_floor hreal
      rw [show ⌊(F.card : ℝ) / 4⌋₊ = F.card / 4 from Nat.floor_div_eq_div F.card 4] at hfl
      exact hfl
    have hTor' : ((m : ℝ) * (2 : ℝ) ^ m * 4 * (m.factorial : ℝ)) /
        (F.card : ℝ) ≤ ε / 8 := by
      simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hTor
    have hOdd' : ((M1CleanTransfer.oddMultZeroSumTuples (perPrimeF A B p Xp)
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) m).card : ℝ) /
        (((perPrimeF A B p Xp).card : ℝ) ^ m * (m.factorial : ℝ)) ≤ ε / 8 := by
      simpa [perPrimeF, hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hOdd
    have hRes := perPrime_factorial_bounds_of_estimates p A B Xp m hXp_lt (by omega)
      ε hε0 hε1 hFge hFle hF4 hSym' hrle' hTor' hOdd'
    refine ⟨le_trans hRes.1 (by linarith), ?_, ?_, ?_⟩
    · have hXratio : |(((Xp : ℝ) ^ m) / (p : ℝ)) - 1| ≤ ε := by
        simpa [hXpdef, M4Collisions.xn, M4Core.X_minus] using hfloorp m hm2 hRange
      have hB : |(((F.card : ℝ) ^ m) / (p : ℝ)) - 1| ≤ 4 * ε := by
        have := hNatp (F.card) Xp m hm2 hRange (by omega) hsize hXratio
        simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using this
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : 2 ≤ 3) (le_of_lt hgood.2.1))
      have hpR : (0 : ℝ) < (p : ℝ) := by linarith
      have hFR : (0 : ℝ) < (F.card : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 4) hF4)
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hratio : ((Composition.mF F m).card : ℝ) / ((p : ℝ) / (m.factorial : ℝ))
          = (((Composition.mF F m).card : ℝ) /
              ((F.card : ℝ) ^ m / (m.factorial : ℝ))) *
            (((F.card : ℝ) ^ m) / (p : ℝ)) := by
        field_simp [hpR.ne', hFR.ne', (pow_pos hFR m).ne', hfac.ne']
      rw [hratio]
      have hA1 : |(((Composition.mF F m).card : ℝ) /
          ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1| ≤ ε := hRes.1
      have hdecomp : (((Composition.mF F m).card : ℝ) /
            ((F.card : ℝ) ^ m / (m.factorial : ℝ))) *
          (((F.card : ℝ) ^ m) / (p : ℝ)) - 1
          = ((((Composition.mF F m).card : ℝ) /
                ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1) *
              (((F.card : ℝ) ^ m) / (p : ℝ)) +
            ((((F.card : ℝ) ^ m) / (p : ℝ)) - 1) := by ring
      have hBabs : |(((F.card : ℝ) ^ m) / (p : ℝ))| ≤ 1 + 4 * ε := by
        calc |(((F.card : ℝ) ^ m) / (p : ℝ))|
            = |((((F.card : ℝ) ^ m) / (p : ℝ)) - 1) + 1| := by
              congr 1
              ring
          _ ≤ |(((F.card : ℝ) ^ m) / (p : ℝ)) - 1| + |(1 : ℝ)| := abs_add_le _ _
          _ ≤ 1 + 4 * ε := by linarith
      have hprod : |(((Composition.mF F m).card : ℝ) /
            ((F.card : ℝ) ^ m / (m.factorial : ℝ))) *
          (((F.card : ℝ) ^ m) / (p : ℝ)) - 1| ≤ 6 * ε := by
        rw [hdecomp]
        have h1 := abs_add_le
          (((((Composition.mF F m).card : ℝ) /
                ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1) *
              (((F.card : ℝ) ^ m) / (p : ℝ)))
          ((((F.card : ℝ) ^ m) / (p : ℝ)) - 1)
        have h2 : |((((Composition.mF F m).card : ℝ) /
                ((F.card : ℝ) ^ m / (m.factorial : ℝ))) - 1) *
              (((F.card : ℝ) ^ m) / (p : ℝ))|
            ≤ ε * (1 + 4 * ε) := by
          rw [abs_mul]
          exact mul_le_mul hA1 hBabs (abs_nonneg _) (le_of_lt hε0)
        nlinarith [h1, h2, hB, hε0, hε1]
      nlinarith [hprod, hεη, hε0, hε1]
    · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
        (by simpa [perPrimeF, hFdef] using hRes.2.1)
    · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
        (by simpa [perPrimeF, hFdef] using hRes.2.2)
  · intro m hm2 hRange
    dsimp only
    set Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) with hXpdef
    set F : Finset (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point :=
      M4Core.dilatedIntervalPoints A B p 1 Xp with hFdef
    set r : ℕ := m - 1 with hrdef
    have hRange2 := hRange2p m hm2 hRange
    have hAnm := hAnp m hm2 hRange2
    have hX8m : 8 ≤ M4Core.X_minus p m := by
      have h16 := hX8p m hm2 hRange2
      have h16' : (16 : ℝ) ^ 3 ≤ (M4Core.X_minus p m : ℝ) := by
        calc (16 : ℝ) ^ 3 ≤ (16 : ℝ) ^ (m + 1) := by
              apply pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (M4Core.X_minus p m : ℝ) := h16
      have h8R : (8 : ℝ) ≤ (M4Core.X_minus p m : ℝ) := by
        norm_num at h16' ⊢
        linarith
      exact_mod_cast h8R
    have hδ2 : C_size / (Real.log (p : ℝ)) ^ 2 ≤ 1 / 2 := by
      have hlogp : 0 < Real.log (p : ℝ) := by
        exact Real.log_pos (by exact_mod_cast (show 1 < p by omega))
      have h2 := hδmp 2 (by norm_num) hKlogp
      have h4 : 4 * (C_size / (Real.log (p : ℝ)) ^ 2) ≤ Real.log 2 / 2 := by
        calc 4 * (C_size / (Real.log (p : ℝ)) ^ 2)
            = (2 : ℝ) * (2 * C_size) / (Real.log (p : ℝ)) ^ 2 := by ring
          _ ≤ Real.log 2 / 2 := h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hd : C_size / (Real.log (p : ℝ)) ^ 2 ≤ (Real.log 2 / 2) / 4 := by linarith
      linarith
    obtain ⟨hFge0, hFle0, hF40⟩ :=
      per_prime_card_bounds_of_size hp hpSize hm2 hRange hX8m hδ2
    have hFge : (1 / 2 : ℝ) * (Xp : ℝ) ≤ (F.card : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFge0
    have hFle : (F.card : ℝ) ≤ 2 * (Xp : ℝ) := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hFle0
    have hF4 : 4 ≤ F.card := by
      simpa [hFdef, hXpdef, M4Core.X_minus] using hF40
    have hXp0 : 0 < Xp := by
      have : 8 ≤ Xp := by simpa [hXpdef, M4Core.X_minus] using hX8m
      omega
    have hXp_lt : Xp < p := by
      simpa [hXpdef, M4Core.X_minus] using
        X_minus_lt_self (le_trans (by norm_num) (le_of_lt hgood.2.1)) hm2
    have hsize : |(F.card : ℝ) - (Xp : ℝ)| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      have := hbound hp m 1 hm2 hRange (by norm_num) (by simp)
      simpa [hFdef, hXpdef, M4Core.X_minus] using this
    have hXp8 : 8 ≤ Xp := by
      simpa [hXpdef, M4Core.X_minus] using hX8m
    rcases eq_or_lt_of_le hm2 with hm2eq | hm2lt
    · -- m = 2, so r = 1
      have hR1 := perPrime_factorial_r_eq_one F (by omega)
      have hR1' : r = 1 := by simp [hrdef, ← hm2eq]
      rw [hR1']
      refine ⟨?_, ?_, ?_⟩
      · simp only [Nat.factorial_one, Nat.cast_one, pow_one, div_one]
        rw [hR1.1]
        have hFR : (0 : ℝ) < (F.card : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 4) hF4)
        field_simp [hFR.ne']
        norm_num
        linarith
      · rw [hR1.2.1]
        linarith
      · rw [hR1.2.2]
        linarith
    · have hm3 : 3 ≤ m := hm2lt
      have hr2 : 2 ≤ r := by simp [r]; omega
      have hr1 : 1 ≤ r := by omega
      have hδmr : ((r : ℝ) * (2 * C_size)) / (Real.log (p : ℝ)) ^ 2 ≤ Real.log 2 / 2 := by
        have hrle : (r : ℝ) ≤ (m : ℝ) := by
          dsimp [r]
          exact_mod_cast Nat.sub_le m 1
        have := hδmp m hm2 hRange
        have hden : 0 ≤ (2 * C_size) / (Real.log (p : ℝ)) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hrle hden
        exact le_trans (by simpa [mul_div_assoc'] using hmul) this
      have hXp2Fr : ((Xp : ℝ) / (F.card : ℝ)) ^ r ≤ 2 :=
        pow_X_div_card_le_two hCpos.le hXp0 hsize hδ2 hδmr hr1
      have hmAprev : m ∈ M4Collisions.admissiblePrevSet K (Nat.log2 (p - 1)) := by
        rw [M4Collisions.admissiblePrevSet, Finset.mem_Icc]
        refine ⟨hm3, Nat.le_floor ?_⟩
        have := mul_le_mul_of_nonneg_left hloglog2k (le_of_lt hK)
        linarith [hRange]
      have hOddPrev := oddMult_ratio_le_of_prev (A := A) (B := B) (K := K)
        (C₀ := C₀) (C_E' := C_E') (p := p) (m := m) (k := Nat.log2 (p - 1))
        (ε := ε) hpG hk2 hm3 hmAprev (hPrevNotBad _) hpLow hSqrtPrevp hXp2Fr hF4 hXp8
      obtain ⟨hSym, hrle, hTor⟩ := per_prime_analytic_estimates (A := A) (B := B)
        (p := p) (m := m) (K := K) (ε := ε) hK hε0 hAnm.1 hRange2 hm2
        hFge hAnm.2.1 hAnm.2.2.1 hAnm.2.2.2
      have hSym' : ((r : ℝ) ^ 2) / (F.card : ℝ) ≤ ε / 8 := by
        dsimp [r]
        simpa [hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using
          weaken_sym (R := F.card) (ε := ε) (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hF4)) hSym
      have hrle' : r ≤ F.card / 4 := by
        have hreal : (r : ℝ) ≤ (F.card : ℝ) / 4 := by
          dsimp [r]
          exact weaken_r_le (R := F.card) hrle
        have hfl : r ≤ ⌊(F.card : ℝ) / 4⌋₊ := Nat.le_floor hreal
        rw [show ⌊(F.card : ℝ) / 4⌋₊ = F.card / 4 from Nat.floor_div_eq_div F.card 4] at hfl
        exact hfl
      have hTor' : ((r : ℝ) * (2 : ℝ) ^ r * 4 * (r.factorial : ℝ)) /
          (F.card : ℝ) ≤ ε / 8 := by
        dsimp [r]
        simpa using weaken_tor (R := F.card) (ε := ε)
          (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hF4)) hTor
      have hOddPrev' : ((M1CleanTransfer.oddMultZeroSumTuples (perPrimeF A B p Xp)
          (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := Xp)) r).card : ℝ) /
          (((perPrimeF A B p Xp).card : ℝ) ^ r * (r.factorial : ℝ)) ≤ ε / 8 := by
        simpa [r, perPrimeF, hFdef, hXpdef, M4Collisions.xn, M4Core.X_minus] using hOddPrev
      have hRes := perPrime_factorial_bounds_of_estimates p A B Xp r hXp_lt hr1
        ε hε0 hε1 hFge hFle hF4 hSym' hrle' hTor' hOddPrev'
      refine ⟨le_trans hRes.1 (by linarith), ?_, ?_⟩
      · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
          (by simpa [perPrimeF, hFdef] using hRes.2.1)
      · exact le_trans (by linarith : 1 - η ≤ 1 - ε)
          (by simpa [perPrimeF, hFdef] using hRes.2.2)



end EllipticCoverage.M4Capstone4
end


/-! ## WeightedFibres -/
section
set_option autoImplicit false

namespace T4.Weighted

open EllipticCoverage
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Ordered affine zero sums over the given residue abscissas.
Neither point multiplicities nor ramified ordinates are discarded. -/
noncomputable def zeroLifts (A B : ℤ) (p : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → ℤ) : Finset (Fin n → (M4Core.shortWeierstrassMod p A B).Point) :=
  Finset.univ.filter fun q =>
    (∑ i, q i) = 0 ∧ ∀ i, ∃ (y : ZMod p)
      (h : (M4Core.shortWeierstrassMod p A B).Nonsingular (x i : ZMod p) y),
      q i = WeierstrassCurve.Affine.Point.some (x i : ZMod p) y h

/-- The geometric input, deliberately separate from the counting argument. -/
def V2 (A B : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], M4Core.IsGoodPrime A B p →
    ∀ (n : ℕ), 3 ≤ n → ∀ (x : Fin n → ℤ),
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    N ≠ 0 → (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs

end T4.Weighted
end


/-! ## WeightedSplitting -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Basic tuple, casting, and characteristic-zero lemmas adapted from
-- sulmone/ai-research, a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9,
-- EllipticCoverage/M4Energy/ConcreteDyadicEnergy.lean.

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace T4.Weighted

open EllipticCoverage EllipticCoverage.M4Energy Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-! ### Splitting a sum over `Fin (2r)` -/

private lemma sum_fin_two_mul {G : Type*} [AddCommMonoid G] {r : ℕ}
    (f : Fin (2 * r) → G) :
    (∑ i : Fin (2 * r), f i) =
      (∑ i : Fin r, f ⟨i.val, by omega⟩) +
        (∑ i : Fin r, f ⟨r + i.val, by omega⟩) := by
  classical
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
    finSumFinEquiv.trans (finCongr (by omega : r + r = 2 * r))
  have h1 : (∑ i : Fin (2 * r), f i) =
      ∑ s : Fin r ⊕ Fin r, f (e s) :=
    (Fintype.sum_equiv e (fun s => f (e s)) f (by intro x; rfl)).symm
  rw [h1, Fintype.sum_sum_type]
  simp only [e, finSumFinEquiv, finCongr, Equiv.trans_apply, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr]
  congr 1

/-! ### Casting integer Semaev evaluations into a ring -/

private lemma pointEval_intCast {F : Type*} [CommRing F] (N : ℕ) (x : Fin N → ℤ)
    (a b : ℤ) :
    M1SemaevEval.pointEval N (fun i => (x i : F)) (a : F) (b : F) =
      (Int.castRingHom F) ∘ M1SemaevEval.pointEval N x a b := by
  funext i
  simp only [Function.comp_apply, M1SemaevEval.pointEval]
  split_ifs <;> rfl

private lemma eval₂_pointEval_intCast {F : Type*} [CommRing F] (N : ℕ)
    (x : Fin N → ℤ) (a b : ℤ) (P : MvPolynomial (Fin (N + 2)) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom F)
        (M1SemaevEval.pointEval N (fun i => (x i : F)) (a : F) (b : F)) P =
      ((MvPolynomial.eval (M1SemaevEval.pointEval N x a b) P : ℤ) : F) := by
  have h := MvPolynomial.eval₂_comp_left (k := Int.castRingHom F)
    (f := RingHom.id ℤ) (g := M1SemaevEval.pointEval N x a b) (p := P)
  simp only [RingHom.comp_id] at h
  rw [pointEval_intCast]
  exact h.symm

/-! ### Generic abscissa tuples and zero-sum pairs -/

def allAbscissaTuples (X : ℕ) (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (1 : ℤ) (X : ℤ))

private noncomputable def abscissaTuple {G : Type*} (xOf : G → ℤ) (r : ℕ)
    (q : (Fin r → G) × (Fin r → G)) : Fin (2 * r) → ℤ :=
  fun i =>
    if h : i.val < r then xOf (q.1 ⟨i.val, h⟩)
    else xOf (q.2 ⟨i.val - r, by omega⟩)


private lemma abscissaTuple_filter_card {G : Type*} (xOf : G → ℤ) (r : ℕ)
    (q : (Fin r → G) × (Fin r → G)) (a : ℤ) :
    (Finset.univ.filter (fun i : Fin (2 * r) => abscissaTuple xOf r q i = a)).card =
      (Finset.univ.filter (fun i : Fin r => xOf (q.1 i) = a)).card +
        (Finset.univ.filter (fun i : Fin r => xOf (q.2 i) = a)).card := by
  classical
  calc
    (Finset.univ.filter (fun i : Fin (2 * r) => abscissaTuple xOf r q i = a)).card
        = ∑ i : Fin (2 * r), (if abscissaTuple xOf r q i = a then 1 else 0) := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = (∑ i : Fin r, (if xOf (q.1 i) = a then 1 else 0)) +
          (∑ i : Fin r, (if xOf (q.2 i) = a then 1 else 0)) := by
          rw [sum_fin_two_mul]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [abscissaTuple]
    _ = (Finset.univ.filter (fun i : Fin r => xOf (q.1 i) = a)).card +
          (Finset.univ.filter (fun i : Fin r => xOf (q.2 i) = a)).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma pairTuples_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (F : Finset G) (xOf : G → ℤ) {r : ℕ}
    (s : Finset ((Fin r → G) × (Fin r → G)))
    (hmem : ∀ q ∈ s, (∀ i, q.1 i ∈ F) ∧ (∀ i, q.2 i ∈ F))
    (hfib : ∀ a : ℤ, (F.filter (fun P => xOf P = a)).card ≤ 2) :
    s.card ≤ 4 ^ r * (s.image (abscissaTuple xOf r)).card := by
  classical
  refine Finset.card_le_mul_card_image _ _ ?_
  intro y hy
  let fib := s.filter (fun q => abscissaTuple xOf r q = y)
  let A : Finset (Fin r → G) :=
    Fintype.piFinset (fun i : Fin r => F.filter (fun P => xOf P = y ⟨i.val, by omega⟩))
  let B : Finset (Fin r → G) :=
    Fintype.piFinset (fun i : Fin r => F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩))
  have hsub : fib ⊆ A ×ˢ B := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqs, hqy⟩ := hq
    obtain ⟨hq1, hq2⟩ := hmem q hqs
    rw [Finset.mem_product]
    constructor
    · rw [Fintype.mem_piFinset] at ⊢
      intro i
      rw [Finset.mem_filter]
      refine ⟨hq1 i, ?_⟩
      have hyi : y ⟨i.val, by omega⟩ = abscissaTuple xOf r q ⟨i.val, by omega⟩ := by
        rw [← hqy]
      rw [hyi, abscissaTuple, dite_eq_left i.isLt]
    · rw [Fintype.mem_piFinset] at ⊢
      intro i
      rw [Finset.mem_filter]
      refine ⟨hq2 i, ?_⟩
      have hyi : y ⟨r + i.val, by omega⟩ = abscissaTuple xOf r q ⟨r + i.val, by omega⟩ := by
        rw [← hqy]
      rw [hyi, abscissaTuple, dite_eq_right (by omega : ¬ r + i.val < r)]
      simp only [add_tsub_cancel_left]
  have hcard : (A ×ˢ B).card ≤ 4 ^ r := by
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    have hA : (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨i.val, by omega⟩)).card) ≤
        ∏ _i : Fin r, (2 : ℕ) := by
      exact Finset.prod_le_prod (fun i _ => hfib _)
    have hB : (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩)).card) ≤
        ∏ _i : Fin r, (2 : ℕ) := by
      exact Finset.prod_le_prod (fun i _ => hfib _)
    calc (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨i.val, by omega⟩)).card) *
          (∏ i : Fin r, (F.filter (fun P => xOf P = y ⟨r + i.val, by omega⟩)).card)
        ≤ (∏ _i : Fin r, (2 : ℕ)) * (∏ _i : Fin r, (2 : ℕ)) :=
          Nat.mul_le_mul hA hB
      _ = 2 ^ r * 2 ^ r := by simp
      _ = 4 ^ r := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
            show 2 * r = r + r by omega, ← pow_add]
  exact le_trans (Finset.card_le_card hsub) hcard

private lemma mem_charZeroAbscissaTuples_of_eval_eq_zero {a b : ℤ} {X n : ℕ}
    (hn : 3 ≤ n) (hΔ : 4 * (a : M4Char0.Qbar) ^ 3 + 27 * (b : M4Char0.Qbar) ^ 2 ≠ 0)
    {x : Fin n → ℤ} (hx : ∀ i, x i ∈ Finset.Icc (1 : ℤ) (X : ℤ))
    (hNval : MvPolynomial.eval (M1SemaevEval.pointEval n x a b)
      (M1SemaevSn.Sn n) = 0) :
    x ∈ M4Char0.charZeroAbscissaTuples a b X n := by
  classical
  rw [M4Char0.mem_charZeroAbscissaTuples]
  refine ⟨hx, ?_⟩
  let xK : Fin n → M4Char0.Qbar := fun i => (x i : M4Char0.Qbar)
  have hSnK : MvPolynomial.eval₂ (Int.castRingHom M4Char0.Qbar)
      (M1SemaevEval.pointEval n xK (a : M4Char0.Qbar) (b : M4Char0.Qbar))
      (M1SemaevSn.Sn n) = 0 := by
    rw [eval₂_pointEval_intCast]
    simp [hNval]
  obtain ⟨y, hns, hsum⟩ :=
    M4Semaev.exists_zero_sum_of_Sn_eq_zero (K := M4Char0.Qbar) (by norm_num)
      n hn (a : M4Char0.Qbar) (b : M4Char0.Qbar) hΔ (fun i => (x i : M4Char0.Qbar)) hSnK
  exact ⟨y, hns, hsum⟩

noncomputable def oddCharZeroTuples (A B : ℤ) (X n : ℕ) : Finset (Fin n → ℤ) :=
  (M4Char0.charZeroAbscissaTuples A B X n).filter
    (fun x => ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin n => x i = a)).card)

/-- Concatenation keeps the order within and between the two halves. -/
private def joinPair {G : Type*} {r : ℕ} (q : (Fin r → G) × (Fin r → G)) :
    Fin (2 * r) → G := fun i =>
  if h : i.val < r then q.1 ⟨i.val, h⟩ else q.2 ⟨i.val - r, by omega⟩

private lemma joinPair_injective {G : Type*} {r : ℕ} :
    Function.Injective (joinPair (G := G) (r := r)) := by
  intro q t h
  apply Prod.ext
  · funext i
    simpa [joinPair] using congrFun h ⟨i.val, by omega⟩
  · funext i
    simpa [joinPair] using congrFun h ⟨r + i.val, by omega⟩

private lemma joinPair_sum {G : Type*} [AddCommGroup G] {r : ℕ}
    (q : (Fin r → G) × (Fin r → G)) :
    (∑ i, joinPair q i) = (∑ i, q.1 i) + (∑ i, q.2 i) := by
  rw [sum_fin_two_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [joinPair]

/-- The integer value is computed *before* reducing the abscissas. -/
noncomputable def snValue (A B : ℤ) {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)

/-- The zero convention for factorization is compatible with the explicit
split below. An integer zero contributes only to the characteristic-zero term. -/
noncomputable def weight (A B : ℤ) (p X r : ℕ) : ℕ :=
  ∑ x ∈ allAbscissaTuples X (2 * r), (snValue A B x).natAbs.factorization p

/-- Split the *point tuples* before counting. The factor 4^r only applies
to the integer-zero part. For every other fibre the map to zeroLifts
is injective, so the valuation pays for the full fibre. -/
theorem odd_le_charZero_add_weight {A B : ℤ} {p X r : ℕ} [Fact p.Prime]
    (hV2 : V2 A B) (hp : M4Core.IsGoodPrime A B p)
    (hr : 2 ≤ r) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p 1 X)
        (pointX (A := A) (B := B) (p := p) (u := 1) (X := X)) r).card ≤
      4 ^ r * (oddCharZeroTuples A B X (2 * r)).card + 2 * weight A B p X r := by
  classical
  let a := A * ((1 : ℕ) : ℤ) ^ 4
  let b := B * ((1 : ℕ) : ℤ) ^ 6
  let F := M4Core.dilatedIntervalPoints A B p 1 X
  let f := pointX (A := A) (B := B) (p := p) (u := 1) (X := X)
  let xs := abscissaTuple f r
  let s := M1CleanTransfer.oddMultZeroSumTuples F f r
  let z := s.filter fun q => snValue A B (xs q) = 0
  let t := s.filter fun q => snValue A B (xs q) ≠ 0
  have hsplit : z.card + t.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s)
      (p := fun q => snValue A B (xs q) = 0)
  have hg : ∀ q ∈ s, ∀ i, joinPair q i ∈ F := by
    intro q hq i
    rw [show s = M1CleanTransfer.oddMultZeroSumTuples F f r from rfl,
      M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hq
    obtain ⟨-, hq1, hq2, -⟩ := hq
    by_cases h : i.val < r
    · simp only [joinPair, dite_eq_left h]
      exact hq1 _
    · simp only [joinPair, dite_eq_right h]
      exact hq2 _
  have hxs : ∀ q i, xs q i = f (joinPair q i) := by
    intro q i
    by_cases h : i.val < r <;> simp [xs, abscissaTuple, joinPair, h]
  have hmem : ∀ q ∈ s, ∀ i, xs q i ∈ Finset.Icc (1 : ℤ) (X : ℤ) := by
    intro q hq i
    rw [hxs]
    exact pointX_mem (A := A) (B := B) (p := p) (u := 1) (X := X) (hg q hq i)
  have hz : z.card ≤ 4 ^ r * (oddCharZeroTuples A B X (2 * r)).card := by
    have hsub : z.image xs ⊆ oddCharZeroTuples A B X (2 * r) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqs, hN⟩ := Finset.mem_filter.mp hq
      rw [oddCharZeroTuples, Finset.mem_filter]
      refine ⟨mem_charZeroAbscissaTuples_of_eval_eq_zero (by omega)
        (by exact_mod_cast hΔ) (hmem q hqs) hN, ?_⟩
      change q ∈ M1CleanTransfer.oddMultZeroSumTuples F f r at hqs
      rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hqs
      obtain ⟨-, -, -, -, c, hc⟩ := hqs
      refine ⟨c, ?_⟩
      dsimp only [xs]
      rw [abscissaTuple_filter_card]
      exact hc
    refine le_trans (pairTuples_card_le F f z ?_
      (pointX_fiber_card_le_two (A := A) (B := B) (p := p) (u := 1) (X := X)))
        (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
    intro q hq
    have hqs : q ∈ M1CleanTransfer.oddMultZeroSumTuples F f r := (Finset.mem_filter.mp hq).1
    rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hqs
    exact ⟨hqs.2.1, hqs.2.2.1⟩
  have ht : t.card ≤ 2 * weight A B p X r := by
    have hmaps : (t : Set _).MapsTo xs (allAbscissaTuples X (2 * r)) := by
      intro q hq
      exact Fintype.mem_piFinset.mpr (hmem q (Finset.mem_filter.mp hq).1)
    rw [Finset.card_eq_sum_card_fiberwise hmaps, weight, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro x _
    by_cases hn : snValue A B x = 0
    · have hempty : t.filter (fun q => xs q = x) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hqt, hqx⟩ := Finset.mem_filter.mp hq
        exact (Finset.mem_filter.mp hqt).2 (hqx ▸ hn)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    have hinj : (t.filter (fun q => xs q = x)).card ≤ (zeroLifts a b p x).card := by
      refine Finset.card_le_card_of_injOn joinPair ?_ joinPair_injective.injOn
      intro q hq
      obtain ⟨hqt, hqx⟩ := Finset.mem_filter.mp hq
      have hqs : q ∈ s := (Finset.mem_filter.mp hqt).1
      have hgf := hg q hqs
      change q ∈ M1CleanTransfer.oddMultZeroSumTuples F f r at hqs
      rw [M1CleanTransfer.oddMultZeroSumTuples, Finset.mem_filter] at hqs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, joinPair_sum q |>.trans hqs.2.2.2.1, ?_⟩
      intro i
      rw [← hqx, hxs]
      exact ⟨_, pointY_spec (A := A) (B := B) (p := p) (u := 1) (X := X) (hgf i)⟩
    have hV' : V2 a b := by simpa [a, b] using hV2
    have hp' : M4Core.IsGoodPrime a b p := by simpa [a, b] using hp
    have hn' : snValue a b x ≠ 0 := by simpa [a, b] using hn
    have hv := hV' p hp' (2 * r) (by omega) x hn'
    have heq : snValue a b x = snValue A B x := by simp [a, b]
    change (zeroLifts a b p x).card ≤ 2 * padicValNat p (snValue a b x).natAbs at hv
    rw [heq] at hv
    rw [Nat.factorization_def _ hp.1]
    exact le_trans hinj hv
  change s.card ≤ _
  rw [← hsplit]
  exact Nat.add_le_add hz ht

end T4.Weighted
end


/-! ## WeightedIncidence -/
section
-- SPDX-License-Identifier: Apache-2.0
-- The prime counting and normalization steps are adapted from
-- sulmone/ai-research, a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9,
-- EllipticCoverage/M4Energy/ConcreteDyadicEnergy.lean.
-- The new weighted sum over primes uses the full factorization, not its support.

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.style.haveILetI false

namespace T4.Weighted

open EllipticCoverage EllipticCoverage.M4Energy Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The sum formula holds for the zero convention as well. -/
theorem weighted_log_le (N : ℤ) (s : Finset ℕ) :
    (∑ p ∈ s, (N.natAbs.factorization p : ℝ) * Real.log p) ≤ Real.log |(N : ℝ)| := by
  have hn : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hn, Real.log_nat_eq_sum_factorization]
  rw [Finsupp.sum_of_support_subset N.natAbs.factorization
    (show N.natAbs.factorization.support ⊆ s ∪ N.natAbs.factorization.support
      from Finset.subset_union_right) _ (by simp)]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left ?_
  intro p hp hps
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hp).resolve_left hps)
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))

/-- On a dyadic block, p-adic valuations can be summed without any loss
depending on the number of coordinates. -/
theorem weighted_block_le (N : ℤ) (s : Finset ℕ) {P : ℕ}
    (hP : 2 ≤ P) (hs : ∀ p ∈ s, P ≤ p) :
    (∑ p ∈ s, (N.natAbs.factorization p : ℝ)) ≤ Real.log |(N : ℝ)| / Real.log P := by
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  rw [le_div_iff₀ hlogP, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (weighted_log_le N s)
  intro p hp
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast hs p hp)) (by positivity)

private lemma log_abs_three_mul_le (Δ0 : ℤ) (hΔ0 : Δ0 ≠ 0) (u P : ℕ)
    (hu : 0 < u) (huP : u < P) (hP : 400000 ≤ P)
    (hconst : Real.log (3 * |(Δ0 : ℝ)|) ≤ (P : ℝ) / 16) :
    Real.log |(((3 * Δ0 * (u : ℤ) : ℤ) : ℝ))| ≤ (P : ℝ) / 8 := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have huRpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hΔabs : (0 : ℝ) < |(Δ0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ0)
  have hcast : (((3 * Δ0 * (u : ℤ) : ℤ) : ℝ)) = 3 * (Δ0 : ℝ) * (u : ℝ) := by
    push_cast; ring
  rw [hcast, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)),
    Real.log_mul (by positivity) (ne_of_gt huRpos),
    Real.log_mul (by norm_num) (ne_of_gt hΔabs)]
  have hlogu : Real.log (u : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log huRpos (by exact_mod_cast (le_of_lt huP))
  have hlogP : Real.log (P : ℝ) ≤ (P : ℝ) / 16 := by
    have hlog := Real.log_natCast_le_rpow_div P (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
    have hsq : (P : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (P : ℝ) := by
      rw [Real.rpow_div_two_eq_sqrt _ (le_of_lt hPpos)]; norm_num
    rw [hsq] at hlog
    have hlog2 : Real.log (P : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
      rw [div_eq_mul_inv] at hlog
      nlinarith [hlog]
    have hsqrt_le : 2 * Real.sqrt (P : ℝ) ≤ (P : ℝ) / 16 := by
      have hP1024 : (1024 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1024 ≤ P)
      have hsqr : Real.sqrt (P : ℝ) ^ 2 = (P : ℝ) := Real.sq_sqrt (le_of_lt hPpos)
      nlinarith [Real.sqrt_nonneg (P : ℝ), hsqr, hP1024]
    exact le_trans hlog2 hsqrt_le
  have hconst' : Real.log 3 + Real.log |(Δ0 : ℝ)| ≤ (P : ℝ) / 16 := by
    simpa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hΔabs)] using hconst
  linarith

private noncomputable def goodP (A B : ℤ) (P u : ℕ) : Finset ℕ := by
  classical
  exact (M3Final.dyadicBlock P).filter
    (fun (p : ℕ) => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ))

private lemma mem_goodP {A B : ℤ} {P u p : ℕ} :
    p ∈ goodP A B P u ↔
      p ∈ M3Final.dyadicBlock P ∧ M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ) := by
  classical
  rw [goodP, Finset.mem_filter]

private lemma goodP_card_lower (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P u : ℕ) (hP : 400000 ≤ P) (hu : 0 < u) (huP : u < P)
    (hconst : Real.log (3 * |(((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ))|) ≤ (P : ℝ) / 16) :
    (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (goodP A B P u).card := by
  classical
  let Δ0 : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let N : ℤ := 3 * Δ0 * (u : ℤ)
  let block := M3Final.dyadicBlock P
  let GoodP := goodP A B P u
  let bad := block.filter (fun p => ¬ (M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ)))
  have hNne : N ≠ 0 := by
    have huZ : (u : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hu
    exact mul_ne_zero (mul_ne_zero (by norm_num) hΔ) huZ
  have hP2 : 2 ≤ P := by omega
  have hbadsub : bad ⊆ (Finset.Ico P (2 * P)).filter
      (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpblock, hpbad⟩ := hp
    rw [M3Final.mem_dyadicBlock] at hpblock
    obtain ⟨hPle, hp2P, hpprime, hpne2⟩ := hpblock
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hPle, hp2P⟩, hpprime, ?_⟩
    by_cases hpu : (p : ℤ) ∣ (u : ℤ)
    · exact dvd_mul_of_dvd_right hpu _
    · have hnotgood : ¬ M4Core.IsGoodPrime A B p := by
        intro hg
        exact hpbad ⟨hg, hpu⟩
      by_cases h3 : 3 < p
      · have hdiv : (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) := by
          by_contra h
          exact hnotgood ⟨hpprime, h3, h⟩
        obtain ⟨k, hk⟩ := hdiv
        refine ⟨3 * (u : ℤ) * k, ?_⟩
        change (3 : ℤ) * (4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ) = (p : ℤ) * (3 * (u : ℤ) * k)
        rw [hk]; ring
      · have hp3 : p = 3 := by
          have hpge2 : 2 ≤ p := hpprime.two_le
          omega
        subst hp3
        refine ⟨(4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ), ?_⟩
        change (3 : ℤ) * (4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ) = 3 * ((4 * A ^ 3 + 27 * B ^ 2) * (u : ℤ))
        ring
  have hbadcard : (bad.card : ℝ) ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) := by
    calc (bad.card : ℝ) ≤
        (((Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ (p : ℤ) ∣ N)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hbadsub
      _ ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) :=
          M3Char0Dyadic.primes_dividing_nonzero_int_card_le N hNne P hP2
  have hlogN : Real.log |(N : ℝ)| ≤ (P : ℝ) / 8 := by
    simpa [N, Δ0] using log_abs_three_mul_le Δ0 (by simpa [Δ0] using hΔ) u P hu huP hP
      (by simpa [Δ0] using hconst)
  have hlogPpos : 0 < Real.log (P : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hbad_le : (bad.card : ℝ) ≤ (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by
    calc (bad.card : ℝ) ≤ Real.log |(N : ℝ)| / Real.log (P : ℝ) := hbadcard
      _ ≤ ((P : ℝ) / 8) / Real.log (P : ℝ) :=
          div_le_div_of_nonneg_right hlogN (le_of_lt hlogPpos)
      _ = (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by ring
  have hsum : GoodP.card + bad.card = block.card := by
    simpa [GoodP, bad, goodP] using
      (Finset.card_filter_add_card_filter_not (s := block)
        (p := fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ)))
  have hcastsum : (GoodP.card : ℝ) + (bad.card : ℝ) = (block.card : ℝ) := by
    exact_mod_cast hsum
  have hdyad : (1 / 4 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (block.card : ℝ) := by
    simpa [block] using M3Final.dyadicBlock_card_lower P hP
  have hquarter : (1 / 4 : ℝ) * (P : ℝ) / Real.log (P : ℝ) =
      (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) +
        (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by ring
  have : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (GoodP.card : ℝ) := by
    linarith
  simpa [GoodP] using this

private lemma weight_sum_le {A B : ℤ} {P m X : ℕ} (H0 C_S : ℝ)
    (hC_Spos : 0 < C_S)
    (hm : 2 ≤ m) (hX : 1 ≤ X) (hP2 : 2 ≤ P)
    (ha : |(A : ℝ)| ≤ H0 * (X : ℝ) ^ 2)
    (hb : |(B : ℝ)| ≤ H0 * (X : ℝ) ^ 3)
    (hC_S : ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H0 * X ^ 2 → |(b : ℝ)| ≤ H0 * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X)) :
    (∑ p ∈ goodP A B P 1, (weight A B p X m : ℝ)) ≤
      ((allAbscissaTuples X (2 * m)).card : ℝ) *
        (C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
  classical
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hs : ∀ p ∈ goodP A B P 1, P ≤ p := fun _ hp =>
    (M3Final.mem_dyadicBlock.mp (mem_goodP.mp hp).1).1
  simp only [weight, Nat.cast_sum]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro x hx
  refine le_trans (weighted_block_le (snValue A B x) _ hP2 hs)
    (div_le_div_of_nonneg_right ?_ hlogP.le)
  by_cases hn : snValue A B x = 0
  · have hlog2X : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
    rw [hn, Int.cast_zero, abs_zero, Real.log_zero]
    positivity
  · have hxabs : ∀ i, |(x i : ℝ)| ≤ (X : ℝ) := by
      intro i
      rw [allAbscissaTuples, Fintype.mem_piFinset] at hx
      have hxi := Finset.mem_Icc.mp (hx i)
      have hxi1 : (0 : ℝ) ≤ (x i : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : (0 : ℤ) ≤ 1) hxi.1)
      rw [abs_of_nonneg hxi1]
      exact_mod_cast hxi.2
    exact hC_S m (X : ℝ) A B x hm (by exact_mod_cast hX) ha hb hxabs hn

private lemma avg_odd_le {A B : ℤ} {P r X : ℕ} (hV2 : V2 A B) (H0 C_S C_E C_E' : ℝ)
    (hC_Spos : 0 < C_S) (_hC_E : 1 ≤ C_E) (_hCE' : 1 ≤ C_E')
    (hr : 2 ≤ r) (hX : 1 ≤ X) (hP : 400000 ≤ P)
    (hH0 : 1 ≤ H0) (hA0 : |(A : ℝ)| ≤ H0) (hB0 : |(B : ℝ)| ≤ H0)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      ((oddCharZeroTuples A B X (2 * r)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
    (hCEpow : (4 : ℝ) ^ r * C_E ^ (2 * r) ≤ C_E' ^ (2 * r))
    (hC_S : ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H0 * X ^ 2 → |(b : ℝ)| ≤ H0 * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C_S * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X))
    (hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (goodP A B P 1).card) :
    let GoodP := goodP A B P 1
    (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
      (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
        (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
          Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let GoodP := goodP A B P 1
  let Cnt : ℝ := (oddCharZeroTuples A B X (2 * r)).card
  have hP2 : 2 ≤ P := by omega
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hGoodposNat : 0 < GoodP.card := by
    have hpos : (0 : ℝ) < (GoodP.card : ℝ) := by
      have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) := by positivity
      exact lt_of_lt_of_le hbase (by simpa [GoodP] using hgoodcardR)
    exact_mod_cast hpos
  have hGoodposR : 0 < (GoodP.card : ℝ) := by exact_mod_cast hGoodposNat
  have hcardAll : ((allAbscissaTuples X (2 * r)).card : ℝ) ≤ (X : ℝ) ^ (2 * r) := by
    have hnat : (allAbscissaTuples X (2 * r)).card ≤ X ^ (2 * r) := by
      rw [allAbscissaTuples, Fintype.card_piFinset]
      have hc : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by
        rw [Int.card_Icc]
        omega
      rw [Finset.prod_const, hc, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hlog2Xnonneg : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg
    have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hIncAttach : (∑ p ∈ GoodP.attach, (weight A B p.1 X r : ℝ)) =
      ∑ p ∈ GoodP, (weight A B p X r : ℝ) := by
    simpa using Finset.sum_attach (s := GoodP)
      (f := fun p => (weight A B p X r : ℝ))
  have hterm : ∀ p ∈ GoodP.attach,
      (letI : Fact p.1.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
       ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
          (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
        (4 : ℝ) ^ r * Cnt + 2 * (weight A B p.1 X r : ℝ) := by
    intro p _
    letI : Fact p.1.Prime :=
      ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
    have h := odd_le_charZero_add_weight (A := A) (B := B) (p := p.1)
      (X := X) (r := r) hV2 (mem_goodP.mp p.2).2.1 hr hΔ
    dsimp only [Cnt]
    exact_mod_cast h
  have hsumE : (∑ p ∈ GoodP.attach,
      (letI : Fact p.1.Prime :=
         ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
       ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
          (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))) ≤
      (GoodP.card : ℝ) * ((4 : ℝ) ^ r * Cnt) +
        2 * (∑ p ∈ GoodP, (weight A B p X r : ℝ)) := by
    calc (∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)))
        ≤ ∑ p ∈ GoodP.attach, ((4 : ℝ) ^ r * Cnt + 2 * (weight A B p.1 X r : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (GoodP.card : ℝ) * ((4 : ℝ) ^ r * Cnt) +
            2 * (∑ p ∈ GoodP, (weight A B p X r : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_attach,
            ← Finset.mul_sum, hIncAttach]
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have ha : |(A : ℝ)| ≤ H0 * (X : ℝ) ^ 2 :=
    hA0.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hXR))
  have hb : |(B : ℝ)| ≤ H0 * (X : ℝ) ^ 3 :=
    hB0.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hXR))
  have hInc : (∑ p ∈ GoodP, (weight A B p X r : ℝ)) ≤
      ((allAbscissaTuples X (2 * r)).card : ℝ) *
        (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ)) := by
    simpa [GoodP] using weight_sum_le (A := A) (B := B) (P := P) (m := r)
      (X := X) H0 C_S hC_Spos hr hX hP2 ha hb hC_S
  have hIncAvg : (∑ p ∈ GoodP, (weight A B p X r : ℝ)) /
        (GoodP.card : ℝ) ≤
      8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
        (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
    have hlogG : (P : ℝ) / 8 ≤ Real.log (P : ℝ) * (GoodP.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hgoodcardR (le_of_lt hlogP)
      field_simp at hmul ⊢
      nlinarith
    have hrecip : 1 / (Real.log (P : ℝ) * (GoodP.card : ℝ)) ≤ 8 / (P : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ p ∈ GoodP, (weight A B p X r : ℝ)) / (GoodP.card : ℝ)
        ≤ (((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / Real.log (P : ℝ))) /
              (GoodP.card : ℝ) := by
          exact div_le_div_of_nonneg_right hInc (le_of_lt hGoodposR)
      _ = ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ))) *
              (1 / (Real.log (P : ℝ) * (GoodP.card : ℝ))) := by
          field_simp
      _ ≤ ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ))) *
              (8 / (P : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hrecip
          positivity
      _ = 8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
            (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          ring
  calc (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))
      ≤ (1 / (GoodP.card : ℝ)) *
          ((GoodP.card : ℝ) * ((4 : ℝ) ^ r * Cnt) +
            2 * (∑ p ∈ GoodP, (weight A B p X r : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hsumE (by positivity)
    _ = (4 : ℝ) ^ r * Cnt + 2 *
            ((∑ p ∈ GoodP, (weight A B p X r : ℝ)) / (GoodP.card : ℝ)) := by
        field_simp [ne_of_gt hGoodposR]
    _ ≤ (4 : ℝ) ^ r *
          (C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) +
          2 *
            (8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
              (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (by simpa [Cnt] using hNonpaired r X hr hX) (by positivity)
        · exact mul_le_mul_of_nonneg_left hIncAvg (by positivity)
    _ ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
          (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
        apply add_le_add
        · calc (4 : ℝ) ^ r *
              (C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48))
              = ((4 : ℝ) ^ r * C_E ^ (2 * r)) *
                  ((2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by ring
            _ ≤ C_E' ^ (2 * r) *
                  ((2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) := by
                apply mul_le_mul_of_nonneg_right hCEpow
                exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
            _ = (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r) := by ring
        · have hnon : 0 ≤ 8 * (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            positivity
          have h : 8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) ≤
              8 * (X : ℝ) ^ (2 * r) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left hcardAll hnon
          calc 2 * (8 * ((allAbscissaTuples X (2 * r)).card : ℝ) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ)))
              ≤ 2 * (8 * (X : ℝ) ^ (2 * r) *
                (C_S * (r : ℝ) * (4 : ℝ) ^ r * Real.log (2 * (X : ℝ)) / (P : ℝ))) := by
                exact mul_le_mul_of_nonneg_left h (by positivity)
            _ = (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
                Real.log (2 * (X : ℝ)) / (P : ℝ)) := by ring

/-- Concrete dyadic bound with base four, conditional on the geometric
estimate for true ordered lifts and the characteristic-zero count. -/
theorem prop_dyadic_oddMult_of_nonpaired (A B : ℤ) (hV2 : V2 A B)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (C_E : ℝ) (hC_E : 1 ≤ C_E)
    (hNonpaired : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      (((M4Char0.charZeroAbscissaTuples A B X (2 * r)).filter
        (fun x => ∃ a : ℤ, Odd (Finset.univ.filter (fun i : Fin (2 * r) => x i = a)).card)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48)) :
    ∃ C₀ C_E' : ℝ, 0 < C₀ ∧ 1 ≤ C_E' ∧ ∃ P₀ : ℕ,
      ∀ (P r X : ℕ), P₀ ≤ P → 2 ≤ r → 1 ≤ X → X < P →
        let GoodP := (M3Final.dyadicBlock P).filter
          (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))
        0 < GoodP.card ∧
        (1 / (GoodP.card : ℝ)) *
          ∑ p ∈ GoodP.attach,
            (letI : Fact p.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
             ((M1CleanTransfer.oddMultZeroSumTuples
                (M4Core.dilatedIntervalPoints A B p.1 1 X)
                (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
          C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
  classical
  let Δ0 : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let H0 : ℝ := max 1 (max |(A : ℝ)| |(B : ℝ)|)
  have hH0 : 1 ≤ H0 := le_max_left _ _
  obtain ⟨C_S, hC_Spos, hC_S⟩ := M4Semaev.log_abs_Sn_eval_le H0 hH0
  let C₀ : ℝ := max 1 (16 * C_S)
  let C_E' : ℝ := max 1 (2 * C_E)
  let P₀ : ℕ := max 400000 (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1)
  have hNonpaired' : ∀ (r X : ℕ), 2 ≤ r → 1 ≤ X →
      ((oddCharZeroTuples A B X (2 * r)).card : ℝ) ≤
        C_E ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) * (X : ℝ) ^ ((r : ℝ) - 1 / 48) := by
    intro r X hr hX
    simpa [oddCharZeroTuples] using hNonpaired r X hr hX
  refine ⟨C₀, C_E', ?_, ?_, P₀, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · exact le_max_left _ _
  · intro P r X hP0 hr hX hXP
    let GoodP := (M3Final.dyadicBlock P).filter
      (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (1 : ℤ))
    have hP : 400000 ≤ P := le_trans (le_max_left _ _) hP0
    have hconst : Real.log (3 * |(Δ0 : ℝ)|) ≤ (P : ℝ) / 16 := by
      have hceil : 16 * Real.log (3 * |(Δ0 : ℝ)|) ≤
          (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) :=
        Nat.le_ceil _
      have hP0R : (Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) : ℝ) + 1 ≤ (P : ℝ) := by
        have hle : Nat.ceil (16 * Real.log (3 * |(Δ0 : ℝ)|)) + 1 ≤ P := by
          exact le_trans (le_max_right _ _) hP0
        exact_mod_cast hle
      nlinarith
    have hgoodcard := goodP_card_lower A B hΔ P 1 hP (by norm_num) (by omega : 1 < P)
      (by simpa [Δ0] using hconst)
    have hgoodcardR : (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) ≤ (GoodP.card : ℝ) := by
      simpa [GoodP, goodP] using hgoodcard
    have hgoodpos : 0 < GoodP.card := by
      have hposR : (0 : ℝ) < (GoodP.card : ℝ) := by
        have hlogP : 0 < Real.log (P : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < P))
        have hbase : (0 : ℝ) < (1 / 8 : ℝ) * (P : ℝ) / Real.log (P : ℝ) :=
          div_pos (by positivity) hlogP
        exact lt_of_lt_of_le hbase hgoodcardR
      exact_mod_cast hposR
    have hA0 : |(A : ℝ)| ≤ H0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hB0 : |(B : ℝ)| ≤ H0 := le_trans (le_max_right _ _) (le_max_right _ _)
    have hCEpow : (4 : ℝ) ^ r * C_E ^ (2 * r) ≤ C_E' ^ (2 * r) := by
      have hCEle : 2 * C_E ≤ C_E' := le_max_right _ _
      have hpow : (2 * C_E) ^ (2 * r) ≤ C_E' ^ (2 * r) :=
        pow_le_pow_left₀ (by nlinarith [hC_E]) hCEle _
      have h2 : (2 * C_E) ^ (2 * r) = (4 : ℝ) ^ r * C_E ^ (2 * r) := by
        rw [mul_pow]
        have h2r : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
          rw [pow_mul]
          norm_num
        rw [h2r]
      rw [h2] at hpow
      exact hpow
    have hAvg := avg_odd_le (A := A) (B := B) (P := P) (r := r) (X := X)
      hV2 H0 C_S C_E C_E' hC_Spos hC_E (le_max_left _ _) hr hX hP hH0 hA0 hB0
      (by simpa [Δ0] using hΔ) hNonpaired' hCEpow hC_S hgoodcardR
    refine ⟨hgoodpos, ?_⟩
    have hAvg' : (1 / (GoodP.card : ℝ)) *
        ∑ p ∈ GoodP.attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
           ((M1CleanTransfer.oddMultZeroSumTuples
              (M4Core.dilatedIntervalPoints A B p.1 1 X)
              (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ)) ≤
        (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
          (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
      simpa [GoodP, goodP] using hAvg
    have hC₀ : 16 * C_S ≤ C₀ := le_max_right _ _
    have hC₀1 : 1 ≤ C₀ := le_max_left _ _
    have hT : 0 ≤ (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
        Real.log (2 * (X : ℝ)) / (P : ℝ) := by
      have hlog2X : 0 ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by positivity)) hlog2X
      · positivity
    have hfirst_nonneg : 0 ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
        (2 * r : ℝ) ^ (2 * r) := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) (by positivity)
    calc (1 / (GoodP.card : ℝ)) *
          ∑ p ∈ GoodP.attach,
            (letI : Fact p.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (Finset.mem_filter.mp p.2).1).2.2.1⟩
             ((M1CleanTransfer.oddMultZeroSumTuples
                (M4Core.dilatedIntervalPoints A B p.1 1 X)
                (pointX (A := A) (B := B) (p := p.1) (u := 1) (X := X)) r).card : ℝ))
        ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (16 * C_S) * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := hAvg'
      _ ≤ (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            C₀ * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          apply add_le_add_right
          exact mul_le_mul_of_nonneg_right hC₀ hT
      _ ≤ C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r)) +
            C₀ * ((r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
          apply add_le_add_left
          calc (X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r)
              = 1 * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r)) := by ring
            _ ≤ C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) *
                  (2 * r : ℝ) ^ (2 * r)) := by
                exact mul_le_mul_of_nonneg_right hC₀1 hfirst_nonneg
      _ = C₀ * ((X : ℝ) ^ ((r : ℝ) - 1 / 48) * C_E' ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * (4 : ℝ) ^ r * (X : ℝ) ^ (2 * r) *
              Real.log (2 * (X : ℝ)) / (P : ℝ)) := by ring

end T4.Weighted
end


/-! ## LocalReduction -/
section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace T4.Reduction
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

section BaseChange

variable {k k' : Type*} [Field k] [Field k'] [DecidableEq k] [DecidableEq k']

/-- Base change from a field of definition into a larger residue field, allowing
    propositional identification of the equation in the larger field. -/
theorem exists_point_embedding (f : k →+* k') (W : Affine k) (V : Affine k')
    (h : W.map f = V) :
    ∃ j : W.Point →+ V.Point, Function.Injective j ∧
      ∀ Q, (j Q).xCoord = f Q.xCoord ∧ (j Q).yCoord = f Q.yCoord := by
  subst V
  let _ : Algebra k k' := f.toAlgebra
  refine ⟨Point.baseChange (W' := W) k k', Point.map_injective (Algebra.ofId k k'), ?_⟩
  intro Q
  cases Q with
  | zero => exact ⟨(map_zero f).symm, (map_zero f).symm⟩
  | some _ _ _ => exact ⟨rfl, rfl⟩

end BaseChange

section Local

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

theorem residue_int_iff (a : v.valuationSubring) (x : ℤ) :
    residue v.valuationSubring a = (x : ResidueField v.valuationSubring) ↔
      v ((a : K) - x) < 1 := by
  rw [← map_intCast (residue v.valuationSubring), ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  change v (v.valuationSubring.subtype (a - x)) < 1 ↔ _
  rw [map_sub, map_intCast]
  rfl

theorem integral_of_mod_int {a : K} {x : ℤ} (h : v (a - x) < 1) : v a ≤ 1 := by
  have hx := (v.mem_valuationSubring_iff (x : K)).mp (intCast_mem v.valuationSubring x)
  simpa only [sub_add_cancel] using v.map_add_le h.le hx

variable [DecidableEq K] [DecidableEq (ResidueField v.valuationSubring)]
    {W : Affine K} [WeierstrassCurve.IsIntegral v.valuationSubring W]
    [(integralModel v.valuationSubring W).IsElliptic]

theorem reduction_coords {P : W.Point} (hP : P ≠ 0) (ha : v P.xCoord ≤ 1) (x y : ℤ) :
    Point.reductionHom v P ≠ 0 ∧
      ((Point.reductionHom v P).xCoord = (x : ResidueField v.valuationSubring) ↔
        v (P.xCoord - x) < 1) ∧
      ((Point.reductionHom v P).yCoord = (y : ResidueField v.valuationSubring) ↔
        v (P.yCoord - y) < 1) := by
  cases P with
  | zero => exact False.elim (hP rfl)
  | some a b hab =>
    change v a ≤ 1 at ha
    have hm : Point.some a b hab ∈ W.nonsingularReduction v := by
      rw [nonsingularReduction_eq_top]
      exact AddSubgroup.mem_top _
    have h' := (some_mem_nonsingularReduction_iff v hab ha).mp hm
    rw [Point.reductionHom_some_of_valuation_le_one v hab ha h']
    exact ⟨Point.some_ne_zero h', residue_int_iff v _ x, residue_int_iff v _ y⟩

/-- Simultaneous control of coordinates and signs under reduction. -/
theorem reduction_iff {P : W.Point}
    {R : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point}
    (hP : P ≠ 0) (hR : R ≠ 0) (x y : ℤ)
    (hx : R.xCoord = (x : ResidueField v.valuationSubring))
    (hy : R.yCoord = (y : ResidueField v.valuationSubring)) :
    ((Point.reductionHom v P = R ∨ Point.reductionHom v P = -R) ↔ v (P.xCoord - x) < 1) ∧
    (Point.reductionHom v P = R ↔ v (P.xCoord - x) < 1 ∧ v (P.yCoord - y) < 1) := by
  by_cases ha : v P.xCoord ≤ 1
  · obtain ⟨hP', hxx, hyy⟩ := reduction_coords v hP ha x y
    rw [← hx] at hxx
    rw [← hy] at hyy
    rw [← hxx, ← hyy]
    refine ⟨⟨?_, Point.eq_or_eq_neg_of_xCoord_eq hP' hR⟩, ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · rw [h]
      · rw [h, Point.xCoord_neg]
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h₁, h₂⟩
      exact Point.eq_of_coords hP' hR h₁ h₂
  · have hzero := (Point.reductionHom_eq_zero_iff v P).mpr (.inr (lt_of_not_ge ha))
    have hnx : ¬v (P.xCoord - x) < 1 := fun h => ha (integral_of_mod_int v h)
    have hn : (0 : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point) ≠ -R := (neg_ne_zero.mpr hR).symm
    simp only [hzero, hnx, Ne.symm hR, hn, or_self, false_and, iff_self, and_self]

end Local

end T4.Reduction
end


/-! ## PadicReduction -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxSynthPendingDepth 5

namespace T4.Reduction

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]

def model (R : Type*) [CommRing R] (A B : ℤ) : Affine R := ⟨0, 0, 0, A, B⟩

theorem model_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : ℤ) :
    (model R A B).map f = model S A B := by
  ext <;> simp [model]

theorem padic_residue_char (p : ℕ) [Fact p.Prime] :
    CharP (ResidueField (PadicAlgCl.valued p).v.valuationSubring) p := by
  let v := (PadicAlgCl.valued p).v
  have hp : p.Prime := Fact.out
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (residue v.valuationSubring) p, residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff (PadicAlgCl p) v]
  change v (v.valuationSubring.subtype (p : v.valuationSubring)) < 1
  rw [map_natCast]
  change Valued.v (p : PadicAlgCl p) < 1
  rw [PadicAlgCl.valuation_p]
  have hlt : 1 < (p : ℝ≥0) := by exact_mod_cast hp.one_lt
  exact (div_lt_one (zero_lt_one.trans hlt)).mpr hlt

theorem padic_val_lt_one (a : PadicAlgCl p) :
    (PadicAlgCl.valued p).v a < 1 ↔ ‖a‖ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  rfl

theorem exists_model_reduction {A B : ℤ} [DecidableEq (PadicAlgCl p)]
    (hg : (model (ZMod p) A B).Δ ≠ 0) :
    ∃ G : Type, ∃ _ : AddCommGroup G,
      ∃ ρ : (model (PadicAlgCl p) A B).Point →+ G,
      ∃ j : (model (ZMod p) A B).Point →+ G,
        Function.Injective j ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
          ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
          (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
            ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1) := by
  classical
  let v := (PadicAlgCl.valued p).v
  let W := model (PadicAlgCl p) A B
  let U := model (ZMod p) A B
  let _ : CharP (ResidueField v.valuationSubring) p := padic_residue_char p
  let f := ZMod.castHom (dvd_refl p) (ResidueField v.valuationSubring)
  have hmodel : (model v.valuationSubring A B).baseChange (PadicAlgCl p) = W :=
    model_map _ A B
  have hInt : WeierstrassCurve.IsIntegral v.valuationSubring W :=
    ⟨⟨_, hmodel.symm⟩⟩
  let V := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
  have hUV : U.map f = V := by
    change (model (ZMod p) A B).map f =
      (integralModel v.valuationSubring W).map (residue v.valuationSubring)
    rw [integralModel_eq_of_baseChange_eq hmodel]
    exact (model_map f A B).trans (model_map (residue v.valuationSubring) A B).symm
  have hgood : (integralModel v.valuationSubring W).IsElliptic := by
    constructor
    rw [← residue_ne_zero_iff_isUnit, ← WeierstrassCurve.map_Δ]
    change V.Δ ≠ 0
    rw [← hUV, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff f f.injective).mpr hg
  obtain ⟨j, hj, hc⟩ := exists_point_embedding f U V hUV
  refine ⟨V.Point, inferInstance, Point.reductionHom (W := W) v, j, hj, ?_⟩
  intro P Q hP hQ x hx
  have hjQ : j Q ≠ 0 := fun he => hQ (hj (he.trans (map_zero j).symm))
  have hjx : (j Q).xCoord = (x : ResidueField v.valuationSubring) := by
    rw [(hc Q).1, hx, map_intCast]
  have hjy : (j Q).yCoord = ((Q.yCoord.val : ℤ) : ResidueField v.valuationSubring) := by
    rw [(hc Q).2, Int.cast_natCast, ← map_natCast f, ZMod.natCast_zmod_val]
  have hh := reduction_iff v hP hjQ x (Q.yCoord.val : ℤ) hjx hjy
  rw [Int.cast_natCast] at hh
  rw [← padic_val_lt_one, ← padic_val_lt_one]
  exact hh

end T4.Reduction
end


/-! ## SignedSeparation -/
section
/-! Finite avoidance for independent choices of signed sums.

All labels are kept, including signs on points reducing to two-torsion.
The avoidance and injectivity arguments take place before reduction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Separation

section Group

variable {E : Type*} [AddCommGroup E] {n : ℕ}

def signedSum (P : Fin n → E) (s : Fin n → Bool) : E :=
  ∑ i, if s i then P i else -P i

theorem finite_double_fibre (h2 : {P : E | P + P = 0}.Finite) (a : E) :
    {P : E | P + P = a}.Finite := by
  by_cases h : ∃ Q : E, Q + Q = a
  · obtain ⟨Q, hQ⟩ := h
    apply (h2.image (fun P => P + Q)).subset
    intro P hP
    refine ⟨P - Q, ?_, sub_add_cancel P Q⟩
    change P + P = a at hP
    change P - Q + (P - Q) = 0
    rw [show P - Q + (P - Q) = P + P - (Q + Q) by abel, hP, hQ, sub_self]
  · exact Set.finite_empty.subset fun P hP => False.elim (h ⟨P, hP⟩)

theorem signedSum_cons (x : E) (P : Fin n → E) (s : Fin (n+1) → Bool) :
    signedSum (Fin.cons x P) s =
      (if s 0 then x else -x) + signedSum P (fun i => s i.succ) := by
  simp only [signedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The possible first points causing an intersection of the two translates
    of the already constructed finite set lie in finitely many fibres of doubling. -/
theorem choose_separating_point (h2 : {P : E | P + P = 0}.Finite)
    (A : Set E) (hA : A.Infinite) (P : Fin n → E) :
    ∃ x ∈ A, ∀ s t : Fin n → Bool, x + signedSum P s ≠ -x + signedSum P t := by
  let bad := ⋃ s : Fin n → Bool, ⋃ t : Fin n → Bool,
    {x : E | x + x = signedSum P t - signedSum P s}
  have hbad : bad.Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => finite_double_fibre h2 _
  obtain ⟨x, hx, hx'⟩ := (hA.sdiff hbad).nonempty
  refine ⟨x, hx, ?_⟩
  intro s t h
  apply hx'
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨t, ?_⟩⟩
  change x + x = signedSum P t - signedSum P s
  calc
    x + x = x + (x + signedSum P s) - signedSum P s := by abel
    _ = signedSum P t - signedSum P s := by rw [h]; abel

/-- Infinite choice sets may be different, overlap or coincide. -/
theorem exists_separated (h2 : {P : E | P + P = 0}.Finite)
    (A : Fin n → Set E) (hA : ∀ i, (A i).Infinite) :
    ∃ P : Fin n → E, (∀ i, P i ∈ A i) ∧ Function.Injective (signedSum P) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨P, hP, hi⟩ := ih (fun i => A i.succ) (fun i => hA i.succ)
    obtain ⟨x, hx, hsep⟩ := choose_separating_point h2 (A 0) (hA 0) P
    refine ⟨Fin.cons x P, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hx
      | succ i => simpa only [Fin.cons_succ] using hP i
    intro s t h
    rw [signedSum_cons, signedSum_cons] at h
    have hz : s 0 = t 0 := by
      cases hs : s 0 <;> cases ht : t 0
      · rfl
      · exact False.elim (hsep (fun i => t i.succ) (fun i => s i.succ)
          (by simpa [hs, ht] using h.symm))
      · exact False.elim (hsep (fun i => s i.succ) (fun i => t i.succ)
          (by simpa [hs, ht] using h))
      · rfl
    rw [hz] at h
    have htail := hi (add_left_cancel h)
    funext i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact congrFun htail i

theorem signedSum_flip (P : Fin n → E) (s : Fin n → Bool) :
    signedSum P (fun i => !(s i)) = -signedSum P s := by
  unfold signedSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases hs : s i <;> simp [hs]

theorem signedSum_ne_zero {P : Fin (n+1) → E} (hP : Function.Injective (signedSum P))
    (s : Fin (n+1) → Bool) : signedSum P s ≠ 0 := by
  intro h
  have hf : signedSum P (fun i => !(s i)) = signedSum P s := by
    rw [signedSum_flip, h, neg_zero]
  have hz := congrFun (hP hf) 0
  change (!(s 0)) = s 0 at hz
  cases hs : s 0 <;> simp [hs] at hz

theorem eq_of_eq_or_neg {P : Fin (n+1) → E} (hP : Function.Injective (signedSum P))
    {s t : Fin (n+1) → Bool} (hs : s 0 = true) (ht : t 0 = true)
    (h : signedSum P s = signedSum P t ∨ signedSum P s = -signedSum P t) : s = t := by
  rcases h with h | h
  · exact hP h
  rw [← signedSum_flip] at h
  have hz := congrFun (hP h) 0
  simp [hs, ht] at hz

end Group

section Curve

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

/-- The missing coordinate of the neutral point is distinguished from the field element 0. -/
def xOpt : W.Point → Option F
  | .zero => none
  | .some x _ _ => some x

theorem xOpt_eq_iff (P Q : W.Point) : xOpt P = xOpt Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => cases Q <;> simp [xOpt, WeierstrassCurve.Affine.Point.neg_def,
      WeierstrassCurve.Affine.Point.neg]
  | some x y h =>
    cases Q with
    | zero => simp [xOpt, WeierstrassCurve.Affine.Point.neg_def,
        WeierstrassCurve.Affine.Point.neg]
    | some u v k =>
      rw [xOpt, xOpt, Option.some.injEq]
      exact WeierstrassCurve.Affine.Point.X_eq_iff

variable [DecidableEq F]

/-- Finite two-torsion for the full nonsingular affine group of a Weierstrass curve. -/
theorem finite_two_torsion [NeZero (2 : F)] (W : WeierstrassCurve.Affine F) :
    {P : W.Point | P + P = 0}.Finite := by
  have hpoly : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro h
    have hc := Cubic.coeff_eq_a (P := W.twoTorsionPolynomial)
    rw [h, Polynomial.coeff_zero] at hc
    change (0 : F) = 4 at hc
    exact (mul_ne_zero (NeZero.ne (2 : F)) (NeZero.ne (2 : F)))
      (by rw [show (2 : F) * 2 = 4 by norm_num, ← hc])
  have hfin := ((Polynomial.finite_setOfPred_isRoot hpoly).image Option.some).insert none
  refine Set.Finite.of_injOn (f := xOpt) ?_ ?_ hfin
  · intro P hP
    cases P with
    | zero => exact Set.mem_insert _ _
    | some x y h =>
      exact Set.mem_insert_of_mem _ ⟨x,
        WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h hP, rfl⟩
  · intro P _ Q hQ hx
    change Q + Q = 0 at hQ
    exact ((xOpt_eq_iff P Q).mp hx).elim id
      fun h => h.trans (eq_neg_of_add_eq_zero_left hQ).symm

theorem exists_separated_points [NeZero (2 : F)] {n : ℕ}
    (A : Fin n → Set W.Point) (hA : ∀ i, (A i).Infinite) :
    ∃ P : Fin n → W.Point, (∀ i, P i ∈ A i) ∧ Function.Injective (signedSum P) :=
  exists_separated (finite_two_torsion W) A hA

theorem signedSum_xOpt_injOn {n : ℕ} {P : Fin (n+1) → W.Point}
    (hP : Function.Injective (signedSum P)) :
    Set.InjOn (fun s => xOpt (signedSum P s)) {s : Fin (n+1) → Bool | s 0 = true} := by
  intro s hs t ht h
  exact eq_of_eq_or_neg hP hs ht ((xOpt_eq_iff _ _).mp h)

end Curve

end T4.Separation
end


/-! ## AffineExistence -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Reduction

open EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve.Affine

theorem short_discriminant_ne_zero {F : Type*} [Field F] [CharZero F]
    {A B : ℤ} {p : ℕ} (hg : M4Core.IsGoodPrime A B p) :
    (shortWeierstrass (A : F) (B : F)).Δ ≠ 0 := by
  have h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun he =>
    hg.2.2 (by rw [he]; exact dvd_zero _)
  have hF : 4 * (A : F) ^ 3 + 27 * (B : F) ^ 2 ≠ 0 := by exact_mod_cast h
  have hd : (shortWeierstrass (A : F) (B : F)).Δ =
      -16 * (4 * (A : F) ^ 3 + 27 * (B : F) ^ 2) := by
    simp [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hd]
  exact mul_ne_zero (by norm_num) hF

theorem exists_affine_point {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    {A B : ℤ} {p : ℕ} (hg : M4Core.IsGoodPrime A B p) (x : F) :
    ∃ P : (shortWeierstrass (A : F) (B : F)).Point,
      P ≠ 0 ∧ P.xCoord = x ∧ T4.Separation.xOpt P = some x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + (A : F) * x + B) zero_lt_two
  have hxy : (shortWeierstrass (A : F) (B : F)).Nonsingular x y :=
    (equation_iff_nonsingular_of_Δ_ne_zero (short_discriminant_ne_zero hg)).mp
      ((shortWeierstrass_equation _ _ _ _).mpr hy)
  exact ⟨.some x y hxy, Point.some_ne_zero hxy, rfl, rfl⟩

end T4.Reduction
end


/-! ## GoodReduction -/
section
/-! Reduction of the fixed short Weierstrass model over the algebraic closure of ℚₚ.
The target may be larger than the group of points over the prime field.
The embedding of the latter is injective, also at the self-opposite points. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Reduction

open EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev

theorem exists_reduction {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    (hg : M4Core.IsGoodPrime A B p) :
    ∃ G : Type, ∃ _ : AddCommGroup G,
      ∃ ρ : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point →+ G,
      ∃ j : (M4Core.shortWeierstrassMod p A B).Point →+ G,
        Function.Injective j ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
          ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
          (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
            ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1) :=
  exists_model_reduction (A := A) (B := B) (p := p) (M4Core.goodPrime_Δ_ne_zero A B p hg)

end T4.Reduction
end


/-! ## OrbitNorm -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Orbit

theorem norm_conj {p : ℕ} [Fact p.Prime] (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (u : PadicAlgCl p) : ‖σ u‖ = ‖u‖ := by
  simpa only [PadicAlgCl.spectralNorm_eq] using (spectralNorm_eq_of_equiv σ u).symm

/-- A bound on the set of conjugates controls how close to one the
norm of a topologically nilpotent algebraic element can be. -/
theorem norm_pow_le {p : ℕ} [Fact p.Prime] {u : PadicAlgCl p}
    (hu : ‖u‖ < 1) (s : Finset (PadicAlgCl p))
    (hs : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u ∈ s)
    {d : ℕ} (hd : s.card ≤ d) : ‖u‖ ^ d ≤ (p : ℝ)⁻¹ := by
  classical
  let t := s.filter fun y => ∃ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u = y
  have hmem : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u ∈ t :=
    fun σ => Finset.mem_filter.mpr ⟨hs σ, σ, rfl⟩
  have hne : t.Nonempty := ⟨_, hmem 1⟩
  have hsize : t.card ≤ d := le_trans (Finset.card_filter_le _ _) hd
  have hfix : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ (∏ y ∈ t, y) = ∏ y ∈ t, y := by
    intro σ
    have himg : t.image σ = t := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hx).2
        exact hmem (τ.trans σ)
      · intro hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_image.mpr ⟨_, hmem (τ.trans σ.symm), σ.apply_symm_apply (τ u)⟩
    rw [map_prod]
    have hprod := Finset.prod_image (s := t) (f := fun y : PadicAlgCl p => y) σ.injective.injOn
    rw [himg] at hprod
    exact hprod.symm
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ_[p]) (∏ y ∈ t, y)).mpr hfix
  have heq : ‖x‖ = ‖u‖ ^ t.card := by
    calc
      ‖x‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ := (PadicAlgCl.norm_extends p x).symm
      _ = ∏ y ∈ t, ‖y‖ := by rw [hx, norm_prod]
      _ = ∏ _y ∈ t, ‖u‖ := by
        refine Finset.prod_congr rfl ?_
        intro y hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact norm_conj τ u
      _ = ‖u‖ ^ t.card := Finset.prod_const _
  have hlt : ‖x‖ < 1 := heq ▸ pow_lt_one₀ (norm_nonneg _) hu (Finset.card_pos.mpr hne).ne'
  have hbound : ‖x‖ ≤ (p : ℝ)⁻¹ := by
    rw [← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using hlt
  rw [heq] at hbound
  exact (pow_le_pow_of_le_one (norm_nonneg _) hu.le hsize).trans hbound

end T4.Orbit
end


/-! ## LiftChoice -/
section
/-!
Choose integer perturbations in an arbitrarily deep congruence class.
There is no requirement that an ordinate be nonzero in the residue field.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace T4.Lift
open EllipticCoverage M1TwoTorsionSemaev
open T4.Separation WeierstrassCurve.Affine
open scoped Classical
variable {A B : ℤ} {p : ℕ} [hp : Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type} [AddCommGroup G]

noncomputable abbrev Curve (p : ℕ) [Fact p.Prime] (A B : ℤ) :=
  shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)

abbrev ModCurve (p : ℕ) (A B : ℤ) := M4Core.shortWeierstrassMod p A B

def Reduces (ρ : (Curve p A B).Point →+ G) (j : (ModCurve p A B).Point →+ G) : Prop :=
  ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
    ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
    (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
      ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1)

variable {ρ : (Curve p A B).Point →+ G} {j : (ModCurve p A B).Point →+ G}

theorem xOpt_some {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {P : W.Point} {x : K} :
    xOpt P = some x ↔ P ≠ 0 ∧ P.xCoord = x := by
  cases P with
  | zero => simp [xOpt, ← Point.zero_def]
  | some a b h => simp [xOpt, Point.some_ne_zero]

theorem choose_one (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    (Q : (ModCurve p A B).Point) (x y : ℤ) (hQ : xOpt Q = some (x : ZMod p))
    (hy : (p : ℤ) ∣ y - x) :
    ∃ P : (Curve p A B).Point, xOpt P = some (y : PadicAlgCl p) ∧ ρ P = j Q := by
  obtain ⟨P, hP, hx, hop⟩ := Reduction.exists_affine_point hg (y : PadicAlgCl p)
  obtain ⟨hQ0,hQx⟩ := xOpt_some.mp hQ
  have hs : ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 := by
    rw [hx, ← Int.cast_sub, ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', Padic.norm_intCast_lt_one_iff]
    exact hy
  rcases (hr P Q hP hQ0 x hQx).1.mpr hs with h | h
  · exact ⟨P, hop, h⟩
  · exact ⟨-P, xOpt_some.mpr ⟨neg_ne_zero.mpr hP, by rw [Point.xCoord_neg, hx]⟩,
      by rw [map_neg, h, neg_neg]⟩

theorem infinite_choices (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    (Q : (ModCurve p A B).Point) (x : ℤ) (hQ : xOpt Q = some (x : ZMod p))
    (k : ℕ) :
    {P : (Curve p A B).Point | ∃ y : ℤ, y ≡ x [ZMOD (p : ℤ) ^ (k+1)] ∧
      xOpt P = some (y : PadicAlgCl p) ∧ ρ P = j Q}.Infinite := by
  let f : ℤ → ℤ := fun t => x + (p : ℤ) ^ (k+1) * t
  have h (t : ℤ) : (p : ℤ) ^ (k+1) ∣ f t - x :=
    ⟨t, by simp [f]⟩
  choose P hP hrP using fun t : ℤ =>
    choose_one hg hr Q x (f t) hQ ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans (h t))
  have hinj : Function.Injective P := by
    intro s t hst
    have he : (f s : PadicAlgCl p) = (f t : PadicAlgCl p) :=
      Option.some.inj (by rw [← hP s, ← hP t, hst])
    have he' : f s = f t := Int.cast_injective he
    have hne : (p : ℤ) ^ (k+1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    exact mul_left_cancel₀ hne (add_left_cancel he')
  exact Set.infinite_of_injective_forall_mem hinj fun t =>
    ⟨f t, (Int.modEq_iff_dvd.mpr (h t)).symm, hP t, hrP t⟩

theorem choose_lifts (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    {n : ℕ} (Q : Fin n → (ModCurve p A B).Point) (x : Fin n → ℤ)
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (k : ℕ) :
    ∃ (P : Fin n → (Curve p A B).Point) (y : Fin n → ℤ),
      (∀ i, y i ≡ x i [ZMOD (p : ℤ) ^ (k+1)]) ∧
      (∀ i, xOpt (P i) = some (y i : PadicAlgCl p)) ∧
      (∀ i, ρ (P i) = j (Q i)) ∧ Function.Injective (signedSum P) := by
  obtain ⟨P,hP,hi⟩ := exists_separated_points _
    (fun i => infinite_choices hg hr (Q i) (x i) (hQ i) k)
  simp only [Set.mem_ofPred_eq] at hP
  choose y hy hx hr' using hP
  exact ⟨P,y,hy,hx,hr',hi⟩

end T4.Lift
end


/-! ## SignFibres -/
section
/-!
Counting signs above zero-sum tuples. The leading coordinate of the full tuple is
determined by all other coordinates. It contributes no stabilizer factor, even
when its two possible values coincide. No finiteness assumption on the group.
-/

set_option autoImplicit false

namespace T4.Signs

open Finset
open scoped Classical
noncomputable section

variable {ι E : Type*} [AddCommGroup E]

def signed (Q : ι → E) (σ : ι → Bool) (i : ι) : E := if σ i then Q i else -Q i

def opposite (σ : ι → Bool) (i : ι) : Bool := !(σ i)

theorem opposite_opposite (σ : ι → Bool) : opposite (opposite σ) = σ := by
  funext i
  simp [opposite]

theorem signed_opposite (Q : ι → E) (σ : ι → Bool) (i : ι) :
    signed Q (opposite σ) i = -signed Q σ i := by
  cases h : σ i <;> simp [signed, opposite, h]

variable [Fintype ι]

theorem sum_opposite (Q : ι → E) (σ : ι → Bool) :
    (∑ i, signed Q (opposite σ) i) = -(∑ i, signed Q σ i) := by
  simp only [signed_opposite, Finset.sum_neg_distrib]

/-- Number of positions fixed by negation, excluding the completion coordinate. -/
def z (Q : ι → E) : ℕ := (univ.filter fun i => Q i = -Q i).card

/-- All actual tuples admitting a zero-sum completion by a point above the last abscissa. -/
def tuples (Q : ι → E) (L : E) : Finset (ι → E) :=
  (Fintype.piFinset fun i => ({Q i, -Q i} : Finset E)).filter fun P =>
    (∑ i, P i) = L ∨ (∑ i, P i) = -L

theorem mem_tuples {Q : ι → E} {L : E} {P : ι → E} :
    P ∈ tuples Q L ↔
      (∀ i, P i = Q i ∨ P i = -Q i) ∧ ((∑ i, P i) = L ∨ (∑ i, P i) = -L) := by
  simp only [tuples, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton]

/-- Sign labels before quotienting by the simultaneous change of every sign. -/
def labels (Q : ι → E) (L : E) : Finset (ι → Bool) :=
  univ.filter fun σ => (∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L

theorem mem_labels {Q : ι → E} {L : E} {σ : ι → Bool} :
    σ ∈ labels Q L ↔ ((∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L) := by
  simp only [labels, mem_filter, mem_univ, true_and]

def reps (Q : ι → E) (L : E) (j : ι) : Finset (ι → Bool) :=
  (labels Q L).filter fun σ => σ j = true

theorem mem_reps {Q : ι → E} {L : E} {j : ι} {σ : ι → Bool} :
    σ ∈ reps Q L j ↔
      σ j = true ∧ ((∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L) := by
  rw [reps, mem_filter, mem_labels, and_comm]

theorem opposite_mem {Q : ι → E} {L : E} {σ : ι → Bool} (h : σ ∈ labels Q L) :
    opposite σ ∈ labels Q L := by
  rw [mem_labels, sum_opposite]
  rcases mem_labels.mp h with h' | h'
  · exact Or.inr (congrArg Neg.neg h')
  · exact Or.inl (by rw [h', neg_neg])

theorem two_mul_card_reps (Q : ι → E) (L : E) (j : ι) :
    2 * (reps Q L j).card = (labels Q L).card := by
  have h : (reps Q L j).card = ((labels Q L).filter fun σ => ¬σ j = true).card := by
    refine card_bij' (fun σ _ => opposite σ) (fun σ _ => opposite σ) ?_ ?_
      (fun σ _ => opposite_opposite σ) (fun σ _ => opposite_opposite σ)
    · intro σ hσ
      obtain ⟨ha, hb⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨opposite_mem ha, by simp [opposite, hb]⟩
    · intro σ hσ
      obtain ⟨ha, hb⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨opposite_mem ha, by simp [opposite, hb]⟩
  rw [two_mul]
  exact (congrArg ((reps Q L j).card + ·) h).trans
    (card_filter_add_card_filter_not (s := labels Q L) (fun σ => σ j = true))

private theorem local_card (q p : E) (hp : p = q ∨ p = -q) :
    (univ.filter fun b : Bool => (if b then q else -q) = p).card =
      if q = -q then 2 else 1 := by
  by_cases h : q = -q
  · have hh : p = q := hp.elim id (fun he => he.trans h.symm)
    rw [ite_eq_left h, hh]
    simp [h.symm]
  · rw [ite_eq_right h]
    rcases hp with hp | hp
    · rw [hp]
      have hs : (univ.filter fun b : Bool => (if b then q else -q) = q) = {true} := by
        ext b
        cases b <;> simp [Ne.symm h]
      rw [hs, card_singleton]
    · rw [hp]
      have hs : (univ.filter fun b : Bool => (if b then q else -q) = -q) = {false} := by
        ext b
        cases b <;> simp [h]
      rw [hs, card_singleton]

/-- The label fibre has two independent choices precisely at self-opposite coordinates. -/
theorem label_fibre_card {Q : ι → E} {L : E} {P : ι → E} (hP : P ∈ tuples Q L) :
    ((labels Q L).filter fun σ => signed Q σ = P).card = 2 ^ z Q := by
  let C : ι → Finset Bool := fun i => univ.filter fun b =>
    (if b then Q i else -Q i) = P i
  have hf : ((labels Q L).filter fun σ => signed Q σ = P) = Fintype.piFinset C := by
    ext σ
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h i
      exact mem_filter.mpr ⟨mem_univ _, congrFun h.2 i⟩
    · intro h
      have he : signed Q σ = P := funext fun i => (mem_filter.mp (h i)).2
      refine ⟨mem_labels.mpr ?_, he⟩
      rw [he]
      exact (mem_tuples.mp hP).2
  rw [hf, Fintype.card_piFinset]
  calc
    _ = ∏ i, (if Q i = -Q i then 2 else 1 : ℕ) :=
      Finset.prod_congr rfl fun i _ => local_card _ _ ((mem_tuples.mp hP).1 i)
    _ = 2 ^ z Q := by
      rw [← Finset.prod_filter, Finset.prod_const]
      rfl

theorem sign_count (Q : ι → E) (L : E) (j : ι) :
    2 * (reps Q L j).card = 2 ^ z Q * (tuples Q L).card := by
  have h : Set.MapsTo (signed Q) ↑(labels Q L) ↑(tuples Q L) := by
    intro σ hσ
    refine mem_tuples.mpr ⟨?_, mem_labels.mp hσ⟩
    intro i
    cases hsi : σ i <;> simp [signed, hsi]
  rw [two_mul_card_reps, card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _P ∈ tuples Q L, 2 ^ z Q :=
      Finset.sum_congr rfl fun _ hP => label_fibre_card hP
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

variable {n : ℕ}

def complete (P : Fin n → E) : Fin (n+1) → E := Fin.cons (-(∑ i, P i)) P

theorem complete_injective : Function.Injective (complete (n := n) (E := E)) := by
  intro P P' h
  funext i
  simpa only [complete, Fin.cons_succ] using congrFun h i.succ

def fullTuples (Q : Fin n → E) (L : E) : Finset (Fin (n+1) → E) :=
  (tuples Q L).image complete

theorem mem_fullTuples {Q : Fin n → E} {L : E} {P : Fin (n+1) → E} :
    P ∈ fullTuples Q L ↔
      ((P 0 = L ∨ P 0 = -L) ∧ (∀ i : Fin n, P i.succ = Q i ∨ P i.succ = -Q i)) ∧
        (∑ i, P i) = 0 := by
  rw [fullTuples, mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨ht, hs⟩ := mem_tuples.mp hT
    simp only [complete, Fin.cons_zero, Fin.cons_succ, Fin.sum_cons, neg_add_cancel]
    refine ⟨⟨?_, ht⟩, trivial⟩
    rcases hs with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  · rintro ⟨⟨hl, ht⟩, hs⟩
    rw [Fin.sum_univ_succ] at hs
    have he : P 0 = -(∑ i : Fin n, P i.succ) := eq_neg_of_add_eq_zero_left hs
    have he' : (∑ i : Fin n, P i.succ) = -P 0 := by rw [he, neg_neg]
    refine ⟨fun i => P i.succ, mem_tuples.mpr ⟨ht, ?_⟩, ?_⟩
    · rw [he']
      rcases hl with h | h
      · exact Or.inr (congrArg Neg.neg h)
      · exact Or.inl (by rw [h, neg_neg])
    · funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa only [complete, Fin.cons_zero] using he.symm
      · simp only [complete, Fin.cons_succ]

theorem sign_count_full (Q : Fin n → E) (L : E) (j : Fin n) :
    2 * (reps Q L j).card = 2 ^ z Q * (fullTuples Q L).card := by
  rw [fullTuples, card_image_of_injective _ complete_injective, sign_count]

end
end T4.Signs
end


/-! ## ConjPoint -/
section
/-! Coordinatewise conjugation and the orbit bound for signed sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Orbit
open WeierstrassCurve WeierstrassCurve.Affine
open EllipticCoverage.M1TwoTorsionSemaev T4.Signs T4.Separation

section Conjugation

variable {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]

private theorem pointMap_of_baseChange {k K : Type*} [Field k] [Field K] [Algebra k K]
    [DecidableEq K] (U : Affine k) (W : Affine K) (h : U⁄K = W) (f : K →ₐ[k] K) :
    ∃ φ : W.Point →+ W.Point, Function.Injective φ ∧
      ∀ P, (φ P).xCoord = f P.xCoord ∧ (φ P).yCoord = f P.yCoord := by
  subst W
  exact ⟨Point.map (W' := U) f, Point.map_injective f, fun P =>
    ⟨Point.xCoord_map f P, Point.yCoord_map f P⟩⟩

private theorem exists_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
    ∃ φ : W.Point →+ W.Point, Function.Injective φ ∧
      ∀ P, (φ P).xCoord = σ P.xCoord ∧ (φ P).yCoord = σ P.yCoord := by
  let U := shortWeierstrass (A : ℚ_[p]) (B : ℚ_[p])
  have h : U⁄(PadicAlgCl p) = shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p) := by
    simp [U, shortWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  exact pointMap_of_baseChange U _ h σ.toAlgHom

noncomputable def conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
    W.Point →+ W.Point :=
  (exists_conjPoint A B σ).choose

theorem conjPoint_injective (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    Function.Injective (conjPoint A B σ) :=
  (exists_conjPoint A B σ).choose_spec.1

theorem xCoord_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (P : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point) :
    (conjPoint A B σ P).xCoord = σ P.xCoord :=
  ((exists_conjPoint A B σ).choose_spec.2 P).1

theorem yCoord_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (P : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point) :
    (conjPoint A B σ P).yCoord = σ P.yCoord :=
  ((exists_conjPoint A B σ).choose_spec.2 P).2

end Conjugation

theorem map_signedSum {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (f : G →+ H) (P : Fin n → G) (s : Fin n → Bool) :
    f (signedSum P s) = signedSum (fun i => f (P i)) s := by
  rw [signedSum, signedSum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases s i <;> simp

theorem exists_conjugate_set {p n : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type*} [AddCommGroup G] {Q : Fin n → G} {A B : ℤ}
    {P : Fin n → (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point}
    (hfix : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), ∀ i,
      conjPoint A B σ (P i) = P i ∨
        (conjPoint A B σ (P i) = -P i ∧ Q i = -Q i))
    (s : Fin n → Bool) (x₀ : ℤ) :
    ∃ S : Finset (PadicAlgCl p),
      (∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ ((signedSum P s).xCoord - (x₀ : PadicAlgCl p)) ∈ S) ∧
      S.card ≤ 2 ^ z Q := by
  classical
  let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
  let choices : Fin n → Finset W.Point := fun i =>
    if Q i = -Q i then {P i, -P i} else {P i}
  let g : (Fin n → W.Point) → PadicAlgCl p := fun T => (signedSum T s).xCoord - x₀
  refine ⟨(Fintype.piFinset choices).image g, ?_, ?_⟩
  · intro σ
    refine Finset.mem_image.mpr ⟨fun i => conjPoint A B σ (P i), ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      rcases hfix σ i with h | ⟨h, hi⟩
      · rw [h]
        unfold choices
        split <;> simp
      · rw [h]
        unfold choices
        rw [ite_eq_left hi]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · unfold g
      rw [map_sub, map_intCast, ← xCoord_conjPoint, map_signedSum]
  · refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i, (if Q i = -Q i then 2 else 1 : ℕ) := by
        refine Finset.prod_le_prod ?_
        intro i _
        unfold choices
        split
        · exact Finset.card_le_two
        · exact (Finset.card_singleton _).le
      _ = 2 ^ z Q := by rw [← Finset.prod_filter, Finset.prod_const]; rfl

end T4.Orbit
end


/-! ## ConjugateLifts -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace T4.Lift
open T4.Separation T4.Signs T4.Orbit WeierstrassCurve.Affine
variable {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type} [AddCommGroup G]
    {ρ : (Curve p A B).Point →+ G} {j : (ModCurve p A B).Point →+ G}

/-- Conjugation preserves reduction at an affine point whose reduction is
rational over the prime field. It can change the sign only at two-torsion. -/
theorem conjugate_lift (hr : Reduces ρ j) (hj : Function.Injective j)
    {P : (Curve p A B).Point} {Q : (ModCurve p A B).Point}
    {x y : ℤ} (hQ : xOpt Q = some (x : ZMod p))
    (hP : xOpt P = some (y : PadicAlgCl p)) (hrP : ρ P = j Q)
    (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    conjPoint A B σ P = P ∨ (conjPoint A B σ P = -P ∧ Q = -Q) := by
  obtain ⟨hQ0,hQx⟩ := xOpt_some.mp hQ
  obtain ⟨hP0,hPx⟩ := xOpt_some.mp hP
  have hn : conjPoint A B σ P ≠ 0 := fun h =>
    hP0 (conjPoint_injective A B σ (h.trans (map_zero _).symm))
  have hx : (conjPoint A B σ P).xCoord = P.xCoord := by
    rw [xCoord_conjPoint, hPx, map_intCast]
  rcases Point.eq_or_eq_neg_of_xCoord_eq hn hP0 hx with h | h
  · exact Or.inl h
  refine Or.inr ⟨h,hj ?_⟩
  obtain ⟨h1,h2⟩ := (hr P Q hP0 hQ0 x hQx).2.mp hrP
  have h' : ρ (conjPoint A B σ P) = j Q := by
    apply (hr _ Q hn hQ0 x hQx).2.mpr
    rw [hx, yCoord_conjPoint, ← map_natCast σ, ← map_sub, norm_conj]
    exact ⟨h1,h2⟩
  rw [h, map_neg, hrP] at h'
  rw [map_neg]
  exact h'.symm

theorem close_at_label {n : ℕ} (hr : Reduces ρ j)
    {P : Fin (n+1) → (Curve p A B).Point}
    {Q : Fin (n+1) → (ModCurve p A B).Point}
    {L : (ModCurve p A B).Point} {x₀ : ℤ} (hL : xOpt L = some (x₀ : ZMod p))
    (hrP : ∀ i, ρ (P i) = j (Q i)) (hi : Function.Injective (signedSum P))
    {s : Fin (n+1) → Bool} (hs : s ∈ reps Q L 0) :
    ‖(signedSum P s).xCoord - (x₀ : PadicAlgCl p)‖ < 1 := by
  obtain ⟨hL0,hLx⟩ := xOpt_some.mp hL
  apply (hr _ _ (signedSum_ne_zero hi s) hL0 x₀ hLx).1.mp
  have he : ρ (signedSum P s) = j (∑ i, signed Q s i) := by
    simp only [signedSum, signed, map_sum, apply_ite ρ, apply_ite j, map_neg, hrP]
  rw [he]
  rcases (mem_reps.mp hs).2 with h | h
  · exact Or.inl (congrArg j h)
  · exact Or.inr (by rw [h,map_neg])

theorem bound_at_label {n : ℕ} (hr : Reduces ρ j) (hj : Function.Injective j)
    {P : Fin (n+1) → (Curve p A B).Point}
    {Q : Fin (n+1) → (ModCurve p A B).Point}
    {L : (ModCurve p A B).Point} {x₀ : ℤ} (hL : xOpt L = some (x₀ : ZMod p))
    {x y : Fin (n+1) → ℤ} (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p))
    (hP : ∀ i, xOpt (P i) = some (y i : PadicAlgCl p))
    (hrP : ∀ i, ρ (P i) = j (Q i)) (hi : Function.Injective (signedSum P))
    {s : Fin (n+1) → Bool} (hs : s ∈ reps Q L 0) :
    ‖(signedSum P s).xCoord - (x₀ : PadicAlgCl p)‖ ^ (2 ^ z Q : ℕ) ≤ (p : ℝ)⁻¹ := by
  obtain ⟨S, hS, hcard⟩ := exists_conjugate_set (P := P) (Q := Q) (A := A) (B := B)
    (fun σ i => conjugate_lift hr hj (hQ i) (hP i) (hrP i) σ) s x₀
  exact norm_pow_le (close_at_label hr hL hrP hi hs) S hS hcard

end T4.Lift
end


/-! ## ValuationAlgebra -/
section
/-
Elementary algebraic pieces for V2.
Numerical cancellation will be used by the root bound in the valuation ring.
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.ValuationAlgebra

open scoped BigOperators

/-- A finite collection of pairwise nondividing prime elements, each dividing F,
has product dividing F. No UFD hypothesis is needed. -/
theorem product_primes_dvd
    {R ι : Type*} [CommMonoidWithZero R]
    (s : Finset ι) (h : ι → R) (F : R)
    (hprime : ∀ i ∈ s, Prime (h i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ h i ∣ h j)
    (hdivide : ∀ i ∈ s, h i ∣ F) :
    (∏ i ∈ s, h i) ∣ F := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨G, hFG⟩ := hdivide a (Finset.mem_insert_self a s)
    have hp : ∀ i ∈ s, Prime (h i) := by
      intro i hi
      exact hprime i (Finset.mem_insert_of_mem hi)
    have hpa : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ h i ∣ h j := by
      intro i hi j hj hij
      exact hpair i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij
    have hdG : ∀ i ∈ s, h i ∣ G := by
      intro i hi
      have hd : h i ∣ h a * G := by
        rw [← hFG]
        exact hdivide i (Finset.mem_insert_of_mem hi)
      rcases (hp i hi).dvd_or_dvd hd with hia | hiG
      · have hne : i ≠ a := by
          intro heq
          subst i
          exact ha hi
        exact False.elim (hpair i (Finset.mem_insert_of_mem hi) a
          (Finset.mem_insert_self a s) hne hia)
      · exact hiG
    obtain ⟨C, hGC⟩ := ih G hp hpa hdG
    refine ⟨C, ?_⟩
    rw [Finset.prod_insert ha, hFG, hGC, mul_assoc]

/-- Numeric cancellation valid also when the number of zero ordinates is zero.
No division or 2^(z-1) is used, avoiding a natural-subtraction boundary case. -/
theorem lift_count_le_twice_valuation
    (z R e v : ℕ)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : 2 ^ z * R ≤ 2 * e * v) :
    R ≤ 2 * v := by
  have hpow : 0 < (2 : ℕ) ^ z := pow_pos (by decide) z
  have hscaled : 2 ^ z * R ≤ 2 ^ z * (2 * v) := by
    calc
      2 ^ z * R ≤ 2 * e * v := hvaluation
      _ ≤ 2 * (2 ^ z) * v :=
        Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2 hdegree)
      _ = 2 ^ z * (2 * v) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled hpow

/-- The arithmetic endpoint of the sign-label/ramification argument.
The local geometric and valuation facts remain explicit hypotheses. -/
theorem sign_orbit_ramification_bound
    (z R T e v : ℕ)
    (hlabels : 2 * T = 2 ^ z * R)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : T ≤ e * v) :
    R ≤ 2 * v := by
  apply lift_count_le_twice_valuation z R e v hdegree
  calc
    2 ^ z * R = 2 * T := hlabels.symm
    _ ≤ 2 * (e * v) := Nat.mul_le_mul_left 2 hvaluation
    _ = 2 * e * v := by ring





end IntervalSums.ValuationAlgebra
end


/-! ## RootMultiplicityBridge -/
section
/-
  T4 / V2: an arithmetic bridge using distinct univariate roots.
  Compiled with Lean 4.35.0. The p-adic application is in PadicRootBound.
  No extra axiom or admitted proof is declared. The second lemma receives its inputs
  from the sections PadicRootBound and EllipticV2.
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.RootMultiplicityBridge

open Polynomial

/-- In a domain, T distinct roots of F congruent to x modulo π force
    π^T to divide F(x). No UFD, local scheme or separability assumption. -/
theorem pow_dvd_eval_of_distinct_roots
    {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (r : ι → R) (F : Polynomial R) (x π : R)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval (r i) = 0)
    (hcongr : ∀ i ∈ s, π ∣ x - r i) :
    π ^ s.card ∣ F.eval x := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s ha ih =>
    have hRa : F.IsRoot (r a) := hroot a (Finset.mem_insert_self a s)
    obtain ⟨G, hFG⟩ := Polynomial.dvd_iff_isRoot.mpr hRa
    have hinj' : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j := by
      intro i hi j hj hij
      exact hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hroot' : ∀ i ∈ s, G.eval (r i) = 0 := by
      intro i hi
      have hh := hroot i (Finset.mem_insert_of_mem hi)
      rw [hFG, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hh
      have hne : r i ≠ r a := by
        intro heq
        have hia := hinj i (Finset.mem_insert_of_mem hi) a
          (Finset.mem_insert_self a s) heq
        exact ha (hia ▸ hi)
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
    have hcongr' : ∀ i ∈ s, π ∣ x - r i := by
      intro i hi
      exact hcongr i (Finset.mem_insert_of_mem hi)
    have hGs := ih G hinj' hroot' hcongr'
    have hπ := hcongr a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha, pow_succ, hFG,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [mul_comm (π ^ s.card) π]
    exact mul_dvd_mul hπ hGs

/-- Numeric endpoint, once the elliptic construction provides the roots,
    the sign count and the normalized discrete valuation. This is explicitly
    conditional; the elliptic construction must be proved separately. -/
theorem V2_of_root_data
    {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (r : ι → R) (F : Polynomial R) (x π : R)
    (z lifts e v : ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval (r i) = 0)
    (hcongr : ∀ i ∈ s, π ∣ x - r i)
    (hlabels : 2 * s.card = 2 ^ z * lifts)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : ∀ k : ℕ, π ^ k ∣ F.eval x → k ≤ e * v) :
    lifts ≤ 2 * v := by
  have hd := pow_dvd_eval_of_distinct_roots s r F x π hinj hroot hcongr
  exact IntervalSums.ValuationAlgebra.sign_orbit_ramification_bound
    z lifts s.card e v hlabels hdegree (hvaluation s.card hd)




end IntervalSums.RootMultiplicityBridge
end


/-! ## PadicRootBound -/
section
/-!
All valuations in this file are the actual p-adic norm on the algebraic
closure. No extension degree, uniformizer or valuation inequality is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace T4.PadicBound
open Polynomial
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_int (a : ℤ) :
    ‖(a : PadicAlgCl p)‖ = ‖(a : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']

theorem norm_int_le (a : ℤ) : ‖(a : PadicAlgCl p)‖ ≤ 1 := by
  rw [norm_int]
  exact Padic.norm_int_le_one _

theorem lower_of_congr {a N : ℤ} (hN : N ≠ 0)
    (hc : Int.ModEq ((p : ℤ) ^ (padicValNat p N.natAbs + 1)) a N) :
    ((p : ℝ)⁻¹) ^ (padicValNat p N.natAbs) ≤ ‖(a : PadicAlgCl p)‖ := by
  rw [norm_int]
  by_contra! hlt
  have hd : (p : ℤ) ^ (padicValNat p N.natAbs + 1) ∣ a := by
    apply (Padic.norm_int_le_pow_iff_dvd _ _).mp
    apply (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).mpr
    rw [Nat.cast_add, Nat.cast_one]
    rw [show -(↑(padicValNat p N.natAbs) + 1 : ℤ) + 1 = -(↑(padicValNat p N.natAbs) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    exact hlt
  have hh := hc.dvd_iff.mp hd
  rw [← Nat.cast_pow, Int.natCast_dvd] at hh
  exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hN) hh

theorem eval_cast {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Polynomial ℤ) (x : R) :
    f ((F.map (Int.castRingHom R)).eval x) = F.eval₂ (Int.castRingHom S) (f x) := by
  rw [eval_map, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem root_bound {ι : Type*} (s : Finset ι) (r : ι → PadicAlgCl p)
    (F : Polynomial ℤ) (x N : ℤ) (z lifts : ℕ)
    (hN : N ≠ 0)
    (hc : Int.ModEq ((p : ℤ) ^ (padicValNat p N.natAbs + 1)) (F.eval x) N)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval₂ (Int.castRingHom (PadicAlgCl p)) (r i) = 0)
    (hsmall : ∀ i ∈ s, ‖r i - (x : PadicAlgCl p)‖ < 1)
    (hpow : ∀ i ∈ s, ‖r i - (x : PadicAlgCl p)‖ ^ (2 ^ z : ℕ) ≤ (p : ℝ)⁻¹)
    (hlabels : 2 * s.card = 2 ^ z * lifts) :
    lifts ≤ 2 * padicValNat p N.natAbs := by
  classical
  let v := (PadicAlgCl.valued p).v
  let O := v.valuationSubring
  let f := algebraMap O (PadicAlgCl p)
  have dv (a b : O) : a ∣ b ↔ ‖f b‖ ≤ ‖f a‖ := by
    exact (Valuation.valuationSubring.integers v).dvd_iff_le
  have into (a : PadicAlgCl p) (h : ‖a‖ ≤ 1) : a ∈ O :=
    (v.mem_valuationSubring_iff a).mpr (show ‖a‖₊ ≤ 1 from h)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  have hpos : 0 < (p : ℝ)⁻¹ := by positivity
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  let d := (2 : ℕ) ^ z
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hd
  have ha' : ‖a‖ ^ d = (p : ℝ)⁻¹ := by
    rw [← norm_pow, ha, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', Padic.norm_p]
  have hal : ‖a‖ ≤ 1 := (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hd.ne').mp
    (by rw [one_pow, ha']; exact hlt.le)
  let t : O := ⟨a,into a hal⟩
  have ht : f t = a := rfl
  have hf : Function.Injective f := (Valuation.valuationSubring.integers v).1
  have hle (i : ι) (hi : i ∈ s) : ‖r i‖ ≤ 1 := by
    have h := (PadicAlgCl.isNonarchimedean p (r i - x) x).trans
      (max_le (hsmall i hi).le (norm_int_le x))
    rwa [sub_add_cancel] at h
  let rr : ι → O := fun i => if h : i ∈ s then ⟨r i, into _ (hle i h)⟩ else 0
  have hrr (i : ι) (hi : i ∈ s) : f (rr i) = r i := by
    unfold rr
    rw [dite_eq_left hi]
    rfl
  refine IntervalSums.RootMultiplicityBridge.V2_of_root_data s rr
    (F.map (Int.castRingHom O)) (x : O) t z lifts d (padicValNat p N.natAbs)
    ?_ ?_ ?_ hlabels le_rfl ?_
  · intro i hi j hj hij
    exact hinj i hi j hj (by rw [← hrr i hi, ← hrr j hj, hij])
  · intro i hi
    apply hf
    rw [eval_cast, hrr i hi, hroot i hi, map_zero]
  · intro i hi
    rw [dv, map_sub, map_intCast, hrr i hi, ht, norm_sub_rev]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hd.ne').mp
      (ha'.symm ▸ hpow i hi)
  · intro k hk
    have h := (dv _ _).mp hk
    rw [map_pow, ht, norm_pow, eval_cast, map_intCast] at h
    have he : F.eval₂ (Int.castRingHom (PadicAlgCl p)) (x : PadicAlgCl p) =
        ((F.eval x : ℤ) : PadicAlgCl p) := eval₂_at_apply (Int.castRingHom (PadicAlgCl p)) x
    rw [he] at h
    have h0 := (lower_of_congr hN hc).trans h
    have h1 := pow_le_pow_left₀ (by positivity) h0 d
    rw [← pow_mul, ← pow_mul, mul_comm k, pow_mul ‖a‖, ha'] at h1
    rw [mul_comm d]
    exact (pow_le_pow_iff_right_of_lt_one₀ hpos hlt).mp h1

end T4.PadicBound
end


/-! ## ConcreteSigns -/
section
/-! The concrete affine fibres at a prime are exactly the tuples counted by signs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Signs

open EllipticCoverage T4.Weighted T4.Separation

theorem xOpt_eq_some_iff {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {P : W.Point} {x : K} :
    xOpt P = some x ↔ ∃ y, ∃ h : W.Nonsingular x y, P = .some x y h := by
  constructor
  · intro h
    cases P with
    | zero => cases h
    | some u v huv =>
      have he : u = x := Option.some.inj h
      subst x
      exact ⟨v, huv, rfl⟩
  · rintro ⟨y, h, rfl⟩
    rfl

variable {A B : ℤ} {p n : ℕ} [Fact p.Prime]

theorem mem_zeroLifts_iff {x : Fin n → ℤ}
    {P : Fin n → (M4Core.shortWeierstrassMod p A B).Point} :
    P ∈ zeroLifts A B p x ↔
      (∑ i, P i) = 0 ∧ ∀ i, xOpt (P i) = some (x i : ZMod p) := by
  simp only [zeroLifts, Finset.mem_filter, Finset.mem_univ, true_and, xOpt_eq_some_iff]

variable {x : Fin (n+1) → ℤ}
    {Q : Fin (n+1) → (M4Core.shortWeierstrassMod p A B).Point}

theorem zeroLifts_eq_fullTuples (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) :
    zeroLifts A B p x = fullTuples (fun i : Fin n => Q i.succ) (Q 0) := by
  ext P
  rw [mem_zeroLifts_iff, mem_fullTuples, and_comm, and_congr_left_iff]
  intro _
  have he (i : Fin (n+1)) :
      xOpt (P i) = some (x i : ZMod p) ↔ P i = Q i ∨ P i = -Q i := by
    rw [← hQ i, xOpt_eq_iff]
  rw [Fin.forall_fin_succ]
  simp only [he]

theorem sign_count_zeroLifts (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (j : Fin n) :
    2 * (reps (fun i : Fin n => Q i.succ) (Q 0) j).card =
      2 ^ z (fun i : Fin n => Q i.succ) * (zeroLifts A B p x).card := by
  rw [zeroLifts_eq_fullTuples hQ, sign_count_full]

end T4.Signs
end


/-! ## SnSlice -/
section
/-!
One-variable specialization of the Semaev polynomial.
The first slot is free, and the remaining abscissas are integers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Slices

open EllipticCoverage M1SemaevSn M1SemaevEval M1TwoTorsionSemaev
open T4.Separation T4.Signs
open Polynomial

variable {n : ℕ}

noncomputable def snSlice (A B : ℤ) (x : Fin n → ℤ) : Polynomial ℤ :=
  MvPolynomial.eval₂ C
    (pointEval (n+1) (Fin.cons X (fun i => C (x i))) (C A) (C B)) (Sn (n+1))

private theorem map_pointEval {R S : Type*} {m : ℕ} (f : R → S) (x : Fin m → R) (a b : R) :
    f ∘ pointEval m x a b = pointEval m (f ∘ x) (f a) (f b) := by
  funext i
  simp only [Function.comp_apply, pointEval]
  split_ifs <;> rfl

/-- Polynomial evaluation commutes with the specialization over any commutative target. -/
theorem eval₂_snSlice {S : Type*} [CommSemiring S] (f : ℤ →+* S)
    (A B : ℤ) (x : Fin n → ℤ) (b : S) :
    (snSlice A B x).eval₂ f b =
      MvPolynomial.eval₂ f (pointEval (n+1) (Fin.cons b (fun i => f (x i))) (f A) (f B))
        (Sn (n+1)) := by
  rw [snSlice, ← coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, eval₂RingHom_comp_C,
    map_pointEval]
  have ht :
      (eval₂RingHom f b) ∘ (Fin.cons (X : Polynomial ℤ) (fun i => C (x i)) :
        Fin (n+1) → Polynomial ℤ) = (Fin.cons b (fun i => f (x i)) : Fin (n+1) → S) := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, Fin.cons_zero, coe_eval₂RingHom, eval₂_X]
    | succ i => simp only [Function.comp_apply, Fin.cons_succ, coe_eval₂RingHom, eval₂_C]
  rw [ht]
  simp only [coe_eval₂RingHom, eval₂_C]

theorem eval_snSlice (A B : ℤ) (x : Fin n → ℤ) (x₀ : ℤ) :
    (snSlice A B x).eval x₀ =
      MvPolynomial.eval (pointEval (n+1) (Fin.cons x₀ x) A B) (Sn (n+1)) :=
  eval₂_snSlice (RingHom.id ℤ) A B x x₀

/-- Congruent tail abscissas preserve the specialized value modulo any natural modulus. -/
theorem eval_snSlice_modEq (A B x₀ : ℤ) {x' x : Fin n → ℤ} {m : ℕ}
    (h : ∀ i, x' i ≡ x i [ZMOD (m : ℤ)]) :
    (snSlice A B x').eval x₀ ≡ (snSlice A B x).eval x₀ [ZMOD (m : ℤ)] := by
  let f := Int.castRingHom (ZMod m)
  have ht : (fun i => f (x' i)) = (fun i => f (x i)) :=
    funext fun i => (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h i)
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  change f ((snSlice A B x').eval x₀) = f ((snSlice A B x).eval x₀)
  rw [← eval₂_at_apply, ← eval₂_at_apply, eval₂_snSlice, eval₂_snSlice, ht]

theorem eval_snSlice_modEq_pow (A B x₀ : ℤ) {x' x : Fin n → ℤ} {p k : ℕ}
    (h : ∀ i, x' i ≡ x i [ZMOD (p : ℤ)^k]) :
    (snSlice A B x').eval x₀ ≡ (snSlice A B x).eval x₀ [ZMOD (p : ℤ)^k] := by
  rw [← Nat.cast_pow]
  apply eval_snSlice_modEq
  simpa only [Nat.cast_pow] using h

variable {K : Type*} [Field K] [DecidableEq K] {A B : ℤ} {x : Fin n → ℤ}
    {P : Fin n → (shortWeierstrass (A : K) (B : K)).Point} {b : K}

/-- A finite sum supplies a root by completing the zero-sum tuple with its negative. -/
theorem snSlice_root (hn : 3 ≤ n+1)
    (hP : ∀ i, xOpt (P i) = some (x i : K)) (hb : xOpt (∑ i, P i) = some b) :
    (snSlice A B x).eval₂ (Int.castRingHom K) b = 0 := by
  let W := shortWeierstrass (A : K) (B : K)
  let u : Fin (n+1) → K := Fin.cons b (fun i => (x i : K))
  let T : Fin (n+1) → W.Point := Fin.cons (-(∑ i, P i)) P
  have hu : ∀ i, xOpt (T i) = some (u i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [T, u, Fin.cons_zero]
      exact ((xOpt_eq_iff _ _).mpr (Or.inr rfl)).trans hb
    | succ i => simpa only [T, u, Fin.cons_succ] using hP i
  have hcoords : ∀ i, ∃ y, ∃ h : W.Nonsingular (u i) y, T i = .some _ _ h :=
    fun i => xOpt_eq_some_iff.mp (hu i)
  choose y hns hy using hcoords
  have hs : (∑ i, T i) = 0 := by simp only [T, Fin.sum_cons, neg_add_cancel]
  rw [eval₂_snSlice]
  refine M4Semaev.Sn_eq_zero_of_sum_zero_uncond (n+1) hn (A : K) (B : K) u y hns ?_
  exact (Finset.sum_congr rfl (fun i _ => (hy i).symm)).trans hs

theorem snSlice_signed_root (hn : 3 ≤ n+1) (hP : ∀ i, xOpt (P i) = some (x i : K))
    (s : Fin n → Bool) (hb : xOpt (signedSum P s) = some b) :
    (snSlice A B x).eval₂ (Int.castRingHom K) b = 0 := by
  refine snSlice_root (P := signed P s) hn ?_ hb
  intro i
  apply Eq.trans _ (hP i)
  apply (xOpt_eq_iff _ _).mpr
  cases hi : s i <;> simp [signed, hi]

theorem snSlice_root_xCoord (hn : 3 ≤ n+1) (hP : ∀ i, P i ≠ 0)
    (hx : ∀ i, (P i).xCoord = (x i : K)) (hs : (∑ i, P i) ≠ 0) :
    (snSlice A B x).eval₂ (Int.castRingHom K) (∑ i, P i).xCoord = 0 := by
  have hcoord (T : (shortWeierstrass (A : K) (B : K)).Point) (h : T ≠ 0) :
      xOpt T = some T.xCoord := by
    cases T with
    | zero => exact False.elim (h rfl)
    | some _ _ _ => rfl
  exact snSlice_root (P := P) hn (fun i => (hcoord (P i) (hP i)).trans
    (congrArg Option.some (hx i))) (hcoord _ hs)

end T4.Slices
end


/-! ## EllipticV2 -/
section
/-!
A valuation inequality for all ordered affine zero sums at fixed abscissas.
The first abscissa is the free variable of the univariate polynomial.
All remaining abscissas may be perturbed before applying the root bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace T4.Geometric
open EllipticCoverage T4.Separation T4.Signs T4.Slices T4.Weighted T4.Lift

theorem valuation_bound_at {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    (hg : M4Core.IsGoodPrime A B p) {n : ℕ} (hn : 3 ≤ (n+1)+1)
    (x : Fin ((n+1)+1) → ℤ) (Q : Fin ((n+1)+1) → (ModCurve p A B).Point)
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (N : ℤ) (hN : N ≠ 0)
    (heval : (snSlice A B (fun i : Fin (n+1) => x i.succ)).eval (x 0) = N) :
    (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs := by
  classical
  obtain ⟨G,instG,ρ,j,hj,hr⟩ := Reduction.exists_reduction hg
  let _ : AddCommGroup G := instG
  let Qt := fun i : Fin (n+1) => Q i.succ
  let xt := fun i : Fin (n+1) => x i.succ
  have hQt : ∀ i, xOpt (Qt i) = some (xt i : ZMod p) := fun i => hQ i.succ
  have hred : Reduces (A := A) (B := B) (p := p) ρ j := hr
  obtain ⟨P,y,hy,hP,hrP,hi⟩ := choose_lifts hg hred Qt xt hQt (padicValNat p N.natAbs)
  let r := fun s : Fin (n+1) → Bool => (signedSum P s).xCoord
  have hop (s : Fin (n+1) → Bool) : xOpt (signedSum P s) = some (r s) :=
    xOpt_some.mpr ⟨signedSum_ne_zero hi s, rfl⟩
  have hc := eval_snSlice_modEq_pow A B (x 0) hy
  change (snSlice A B xt).eval (x 0) = N at heval
  rw [heval] at hc
  refine PadicBound.root_bound (p := p) (reps Qt (Q 0) 0) r (snSlice A B y)
    (x 0) N (z Qt) (zeroLifts A B p x).card hN hc ?_ ?_ ?_ ?_ (sign_count_zeroLifts hQ 0)
  · intro s hs t ht hst
    exact signedSum_xOpt_injOn hi (show s 0 = true from (mem_reps.mp hs).1)
      (show t 0 = true from (mem_reps.mp ht).1) ((hop s).trans ((congrArg Option.some hst).trans (hop t).symm))
  · intro s _
    exact snSlice_signed_root hn hP s (hop s)
  · intro s hs
    exact close_at_label hred (hQ 0) hrP hi hs
  · intro s hs
    exact bound_at_label hred hj (hQ 0) hQt hP hrP hi hs

/-- No extra geometric or analytic hypothesis. -/
theorem semaev_V2 (A B : ℤ) : V2 A B := by
  classical
  intro p hp hg m hm x N hN
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      by_cases he : (zeroLifts A B p x).Nonempty
      · obtain ⟨Q,hQ⟩ := he
        refine valuation_bound_at hg hm x Q (mem_zeroLifts_iff.mp hQ).2 N hN ?_
        rw [eval_snSlice]
        have hx : (Fin.cons (x 0) (fun i : Fin (n+1) => x i.succ) :
            Fin ((n+1)+1) → ℤ) = x := by
          funext i
          cases i using Fin.cases <;> simp
        rw [hx]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
        exact Nat.zero_le _

end T4.Geometric
end


/-! ## FourFinal -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Focus16Final and the EllipticCoverage theorem statement.
-- This is the explicit good-prime variant, including the previous order.





set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace T4.Final

open EllipticCoverage

theorem theorem_factorial_unconditional_good_primes4 (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ p ∈ S, M4Core.IsGoodPrime A B p) ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          v p * (4 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          |(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F m ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m) ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          let r := m - 1
          |(((Composition.mF F r).card : ℝ) / ((F.card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F r ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F r)) := by
  obtain ⟨C_E, hC_E, hNonpaired⟩ :=
    M4Char0.lem_nonpaired_concrete_of_torsion A B hΔ
      (M4Torsion.uniformBlockTorsionData A B hΔ)
  obtain ⟨C₀, C_E', hC₀, hCE, P₀, hprop⟩ :=
    T4.Weighted.prop_dyadic_oddMult_of_nonpaired A B (T4.Geometric.semaev_V2 A B)
      hΔ C_E hC_E hNonpaired
  exact M4Capstone4.theorem_factorial_of_propBound_good_primes
    A B hΔ C₀ C_E' hC₀ hCE P₀ hprop K hK v hv

end T4.Final
end


/-! ## SharpLambertThreshold4 -/
section
-- SPDX-License-Identifier: Apache-2.0
/-
Numerical base-4 specialization adapted from lean/SharpLambertThreshold.lean.
Every literal base 16 becomes base 4; auxiliary constants are unchanged.
The original proof is reused with attribution; this is not a new elliptic input.
The previous T16 sources and certificates are unchanged.
-/

/-
# The positive Lambert threshold for factorial4

The positive inverse of w |-> w * exp w is constructed here from the
intermediate value theorem and strict monotonicity. No Lambert-W existence
or asymptotic property is assumed. The construction is total on the reals,
with value zero at negative inputs; only positive inputs are used eventually.

The finite Stirling threshold below is adapted from
sulmone/ai-research, elliptic-interval-sums, commit
a2a8dcb2e7e766afcc05254f09f30c3accc4f4e9 (Apache-2.0),
M3DensityAssembly/FactorialAndExtraTheorems.lean.
-/










set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.SharpLambertThreshold4

open Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

lemma mul_exp_strictMonoOn :
    StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici 0) := by
  intro x hx y hy hxy
  calc
    x * Real.exp x < y * Real.exp x := mul_lt_mul_of_pos_right hxy (Real.exp_pos x)
    _ ≤ y * Real.exp y :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le) hy

lemma exists_nonneg_mul_exp (z : ℝ) (hz : 0 ≤ z) :
    ∃ w : ℝ, 0 ≤ w ∧ w * Real.exp w = z := by
  have hf : Continuous (fun w : ℝ => w * Real.exp w) :=
    continuous_id.mul Real.continuous_exp
  have hleft : (0 : ℝ) * Real.exp 0 ≤ z := by simpa using hz
  have hexp : 1 ≤ Real.exp z := by
    simpa using Real.exp_le_exp.mpr hz
  have hright : z ≤ z * Real.exp z := le_mul_of_one_le_right hz hexp
  obtain ⟨w, hw, heq⟩ :=
    intermediate_value_Icc hz hf.continuousOn ⟨hleft, hright⟩
  exact ⟨w, hw.1, heq⟩

noncomputable def positiveLambertW (z : ℝ) : ℝ :=
  if hz : 0 ≤ z then Classical.choose (exists_nonneg_mul_exp z hz) else 0

lemma positiveLambertW_spec (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ positiveLambertW z ∧ positiveLambertW z * Real.exp (positiveLambertW z) = z := by
  unfold positiveLambertW
  rw [dite_eq_left hz]
  exact Classical.choose_spec (exists_nonneg_mul_exp z hz)

lemma positiveLambertW_pos (z : ℝ) (hz : 0 < z) : 0 < positiveLambertW z := by
  have hs := positiveLambertW_spec z hz.le
  by_contra hn
  have hzero : positiveLambertW z = 0 := le_antisymm (le_of_not_gt hn) hs.1
  rw [hzero, zero_mul] at hs
  linarith [hs.2]

lemma positiveLambertW_unique (z w : ℝ) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (heq : w * Real.exp w = z) : w = positiveLambertW z := by
  have hs := positiveLambertW_spec z hz
  exact mul_exp_strictMonoOn.injOn hw hs.1 (heq.trans hs.2.symm)

theorem positiveLambertW_tendsto_atTop : Tendsto positiveLambertW atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  let B : ℝ := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  filter_upwards [eventually_ge_atTop (B * Real.exp B + 1)] with z hz
  have hfB : 0 ≤ B * Real.exp B := mul_nonneg hB (Real.exp_pos B).le
  have hz0 : 0 ≤ z := by linarith
  have hs := positiveLambertW_spec z hz0
  have hBW : B ≤ positiveLambertW z := by
    by_contra hn
    have hlt : positiveLambertW z < B := lt_of_not_ge hn
    have h := mul_exp_strictMonoOn hs.1 hB hlt
    dsimp only at h
    rw [hs.2] at h
    linarith
  exact (le_max_left b 0).trans hBW

noncomputable def Lambda (p : ℕ) : ℝ := Real.log (Real.log (p : ℝ))

noncomputable def thresholdW (p : ℕ) : ℝ :=
  positiveLambertW (Lambda p / (4 * Real.exp 1))

noncomputable def thresholdY (p : ℕ) : ℝ := Lambda p / thresholdW p

/-- The finite initial convention is exactly m(0)=m(1)=m(2)=2. -/
noncomputable def order (p : ℕ) : ℕ :=
  if 3 ≤ p then Nat.ceil (thresholdY p) else 2

noncomputable def reserve (p : ℕ) : ℝ := Real.log (2 + (order p : ℝ))

lemma Lambda_tendsto_atTop : Tendsto Lambda atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma thresholdW_tendsto_atTop : Tendsto thresholdW atTop atTop := by
  have hz : Tendsto (fun p => Lambda p / (4 * Real.exp 1)) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using
      Tendsto.const_mul_atTop (by positivity : 0 < (4 * Real.exp 1)⁻¹)
        Lambda_tendsto_atTop
  exact positiveLambertW_tendsto_atTop.comp hz

lemma thresholdW_spec (p : ℕ) (hL : 0 < Lambda p) :
    0 < thresholdW p ∧ thresholdW p * Real.exp (thresholdW p) =
      Lambda p / (4 * Real.exp 1) := by
  have hz : 0 < Lambda p / (4 * Real.exp 1) := by positivity
  exact ⟨positiveLambertW_pos _ hz, (positiveLambertW_spec _ hz.le).2⟩

lemma thresholdY_eq (p : ℕ) (hL : 0 < Lambda p) :
    thresholdY p = (4 * Real.exp 1) * Real.exp (thresholdW p) := by
  obtain ⟨hW, heq⟩ := thresholdW_spec p hL
  unfold thresholdY
  apply (div_eq_iff (ne_of_gt hW)).mpr
  have hs := (eq_div_iff (by positivity : (4 : ℝ) * Real.exp 1 ≠ 0)).mp heq
  calc
    Lambda p = (thresholdW p * Real.exp (thresholdW p)) * (4 * Real.exp 1) := hs.symm
    _ = (4 * Real.exp 1 * Real.exp (thresholdW p)) * thresholdW p := by ring

theorem thresholdY_tendsto_atTop : Tendsto thresholdY atTop atTop := by
  have hbase : Tendsto (fun p => (4 * Real.exp 1) * Real.exp (thresholdW p))
      atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_exp_atTop.comp thresholdW_tendsto_atTop)
  have heq : thresholdY =ᶠ[atTop]
      (fun p => (4 * Real.exp 1) * Real.exp (thresholdW p)) := by
    filter_upwards [Lambda_tendsto_atTop.eventually (eventually_gt_atTop 0)] with p hp
    exact thresholdY_eq p hp
  exact Filter.Tendsto.congr' heq.symm hbase

theorem order_tendsto_atTop : Tendsto (fun p => (order p : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ thresholdY_tendsto_atTop
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with p hp
  simp only [order, ite_eq_left hp]
  exact Nat.le_ceil _

theorem reserve_tendsto_atTop : Tendsto reserve atTop atTop := by
  have hplus : Tendsto (fun p => 2 + (order p : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun p => by linarith) order_tendsto_atTop
  exact Real.tendsto_log_atTop.comp hplus

/-- Finite Stirling adapter; the constructed positive inverse supplies its W. -/
theorem lambert_W_sufficient_threshold
    (Λ W : ℝ) (hΛ : 0 < Λ) (hW : 0 < W)
    (hWdef : W * Real.exp W = Λ / (4 * Real.exp 1))
    (m : ℕ) (hm : m = Nat.ceil (Λ / W)) :
    Real.sqrt (2 * Real.pi * m) ≤
      (Nat.factorial m : ℝ) / ((4 : ℝ) ^ m * Real.exp Λ) := by
  have hWne : W ≠ 0 := ne_of_gt hW
  have hΛeq : Λ = W * Real.exp W * (4 * Real.exp 1) := by
    rw [hWdef]
    field_simp
  have hratio : Λ / W = 4 * Real.exp 1 * Real.exp W := by
    rw [hΛeq]
    field_simp
  have hmge : Λ / W ≤ (m : ℝ) := by
    rw [hm]
    exact Nat.le_ceil _
  have hmposR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hΛ hW) hmge
  have hbasege : 4 * Real.exp 1 * Real.exp W ≤ (m : ℝ) := by
    rw [← hratio]
    exact hmge
  have hWm : Λ ≤ W * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmge hW.le
    rwa [mul_div_cancel₀ Λ hWne] at h
  have hWm' : Λ ≤ (m : ℝ) * W := by simpa [mul_comm] using hWm
  have hpow_ge : (4 * Real.exp 1 * Real.exp W) ^ m ≤ (m : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) hbasege m
  have hpow_eq :
      (4 * Real.exp 1 * Real.exp W) ^ m
        = (4 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp ((m : ℝ) * W) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one]
  have hcore : (4 : ℝ) ^ m * Real.exp Λ
      ≤ ((m : ℝ) / Real.exp 1) ^ m := by
    have h1 : (4 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp ((m : ℝ) * W)
        ≤ (m : ℝ) ^ m := by
      rw [← hpow_eq]
      exact hpow_ge
    have h2 : (4 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp Λ
        ≤ (4 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp ((m : ℝ) * W) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.exp_le_exp.mpr hWm'
      · positivity
    have h3 : (4 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp Λ
        ≤ (m : ℝ) ^ m := le_trans h2 h1
    have h3' : (4 : ℝ) ^ m * Real.exp Λ * Real.exp (m : ℝ)
        ≤ (m : ℝ) ^ m := by
      calc (4 : ℝ) ^ m * Real.exp Λ * Real.exp (m : ℝ)
          = (4 : ℝ) ^ m * Real.exp (m : ℝ) * Real.exp Λ := by ring
        _ ≤ (m : ℝ) ^ m := h3
    have h4 : (4 : ℝ) ^ m * Real.exp Λ
        ≤ (m : ℝ) ^ m / Real.exp (m : ℝ) := by
      rw [le_div_iff₀ (Real.exp_pos (m : ℝ))]
      exact h3'
    have hdiv : (m : ℝ) ^ m / Real.exp (m : ℝ)
        = ((m : ℝ) / Real.exp 1) ^ m := by
      rw [div_pow]
      congr 1
      rw [← Real.exp_nat_mul, mul_one]
    rwa [hdiv] at h4
  have hst := Stirling.le_factorial_stirling m
  have hstep : Real.sqrt (2 * Real.pi * (m : ℝ)) * ((4 : ℝ) ^ m * Real.exp Λ)
      ≤ (Nat.factorial m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcore
      (Real.sqrt_nonneg (2 * Real.pi * (m : ℝ)))
    exact le_trans hmul hst
  have hpos : (0 : ℝ) < (4 : ℝ) ^ m * Real.exp Λ := by positivity
  rw [le_div_iff₀ hpos]
  exact hstep


theorem order_div_Lambda_tendsto_zero :
    Tendsto (fun p => (order p : ℝ) / Lambda p) atTop (𝓝 0) := by
  have hW : Tendsto (fun p => 1 / thresholdW p) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp thresholdW_tendsto_atTop
  have hL : Tendsto (fun p => 1 / Lambda p) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp Lambda_tendsto_atTop
  have hbound : Tendsto (fun p => 1 / thresholdW p + 1 / Lambda p) atTop (𝓝 0) := by
    simpa only [zero_add] using hW.add hL
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [Lambda_tendsto_atTop.eventually (eventually_gt_atTop 0)] with p hLp
    exact div_nonneg (by positivity) hLp.le
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      Lambda_tendsto_atTop.eventually (eventually_gt_atTop 0)] with p hp hLp
    have hWp : 0 < thresholdW p := (thresholdW_spec p hLp).1
    have hYp : 0 < thresholdY p := div_pos hLp hWp
    have hceil : (order p : ℝ) ≤ thresholdY p + 1 := by
      simpa only [order, ite_eq_left hp] using (Nat.ceil_lt_add_one hYp.le).le
    calc
      (order p : ℝ) / Lambda p ≤ (thresholdY p + 1) / Lambda p :=
        div_le_div_of_nonneg_right hceil hLp.le
      _ = 1 / thresholdW p + 1 / Lambda p := by
        unfold thresholdY
        field_simp [ne_of_gt hWp, ne_of_gt hLp]

theorem eventually_order_le (K : ℝ) (hK : 0 < K) :
    ∀ᶠ p : ℕ in atTop, (order p : ℝ) ≤ K * Lambda p := by
  filter_upwards [Lambda_tendsto_atTop.eventually (eventually_gt_atTop 0),
    order_div_Lambda_tendsto_zero.eventually (Iio_mem_nhds hK)] with p hL hratio
  exact (div_le_iff₀ hL).mp hratio.le

lemma eventually_reserve_le_half_sqrt :
    ∀ᶠ p : ℕ in atTop, reserve p ≤ Real.sqrt (order p : ℝ) / 2 := by
  have hsmall : (fun p => Real.log (order p : ℝ)) =o[atTop]
      (fun p => (order p : ℝ) ^ (1 / 2 : ℝ)) := by
    simpa only [Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
        order_tendsto_atTop
  filter_upwards [hsmall.def (by norm_num : (0 : ℝ) < 1 / 4),
    order_tendsto_atTop.eventually (eventually_ge_atTop 2)] with p hb hm2
  have hmpos : (0 : ℝ) < (order p : ℝ) := by linarith
  have hlognn : 0 ≤ Real.log (order p : ℝ) := Real.log_nonneg (by linarith)
  have hrpnn : 0 ≤ (order p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hmpos.le _
  have hb' : Real.log (order p : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (order p : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlognn, abs_of_nonneg hrpnn,
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg (order p : ℝ))] using hb
  have hlog : Real.log (2 + (order p : ℝ)) ≤ 2 * Real.log (order p : ℝ) := by
    have harg : 2 + (order p : ℝ) ≤ (order p : ℝ) ^ 2 := by nlinarith
    have h := Real.log_le_log (by positivity : 0 < 2 + (order p : ℝ)) harg
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  change Real.log (2 + (order p : ℝ)) ≤ Real.sqrt (order p : ℝ) / 2
  linarith

/-- The literal factorial4 condition, with log(2p) and a reserve tending
to infinity, holds for the actual Lambert-selected integer order. -/
theorem eventually_factorial_eligibility :
    ∀ᶠ p : ℕ in atTop,
      reserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        ((order p).factorial : ℝ) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    Lambda_tendsto_atTop.eventually (eventually_gt_atTop 0),
    eventually_reserve_le_half_sqrt] with p hp hL hreserve
  obtain ⟨hW, hWdef⟩ := thresholdW_spec p hL
  have hm : order p = Nat.ceil (Lambda p / thresholdW p) := by
    simp only [order, ite_eq_left hp, thresholdY]
  have hst := lambert_W_sufficient_threshold (Lambda p) (thresholdW p) hL hW hWdef
    (order p) hm
  have hst' : Real.sqrt (2 * Real.pi * (order p : ℝ)) *
      ((4 : ℝ) ^ order p * Real.exp (Lambda p)) ≤ ((order p).factorial : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hst
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
  have hlogpos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hexp : Real.exp (Lambda p) = Real.log (p : ℝ) := by
    unfold Lambda
    exact Real.exp_log hlogpos
  have hlog2p : Real.log (2 * (p : ℝ)) ≤ 2 * Real.exp (Lambda p) := by
    rw [hexp, Real.log_mul (by norm_num) (by linarith : (p : ℝ) ≠ 0)]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hpR
    linarith
  have hroot : Real.sqrt (order p : ℝ) ≤ Real.sqrt (2 * Real.pi * (order p : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have hmnn : (0 : ℝ) ≤ (order p : ℝ) := by positivity
    nlinarith [Real.one_le_pi_div_two]
  have hbudget : 2 * reserve p ≤ Real.sqrt (2 * Real.pi * (order p : ℝ)) := by
    linarith
  have hreserve0 : 0 ≤ reserve p := by
    apply Real.log_nonneg
    have hmnn : (0 : ℝ) ≤ (order p : ℝ) := by positivity
    linarith
  calc
    reserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        reserve p * (4 : ℝ) ^ order p * (2 * Real.exp (Lambda p)) :=
      mul_le_mul_of_nonneg_left hlog2p (by positivity)
    _ = (2 * reserve p) * ((4 : ℝ) ^ order p * Real.exp (Lambda p)) := by ring
    _ ≤ Real.sqrt (2 * Real.pi * (order p : ℝ)) *
        ((4 : ℝ) ^ order p * Real.exp (Lambda p)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ ≤ ((order p).factorial : ℝ) := hst'

/-- All input conditions of the numerical base-4 interface hold together, for every fixed K>0. -/
theorem eventually_admissible (K : ℝ) (hK : 0 < K) :
    ∀ᶠ p : ℕ in atTop, 2 ≤ order p ∧
      (order p : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
      reserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        ((order p).factorial : ℝ) := by
  filter_upwards [order_tendsto_atTop.eventually (eventually_ge_atTop 2),
    eventually_order_le K hK, eventually_factorial_eligibility] with p hm hRange hfac
  exact ⟨by exact_mod_cast hm, hRange, hfac⟩

/-- A generic consumer interface: the Lambert order can be substituted into
any eventual the numerical base-4 interface conclusion, with the actual reserve defined above. -/
theorem eventual_transfer (K : ℝ) (hK : 0 < K) (Q : ℕ → ℕ → Prop)
    (hQ : ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
      reserve p * (4 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (m.factorial : ℝ) →
      Q p m) :
    ∀ᶠ p : ℕ in atTop, Q p (order p) := by
  filter_upwards [hQ, eventually_admissible K hK] with p hprop hp
  exact hprop (order p) hp.1 hp.2.1 hp.2.2

end IntervalSums.SharpLambertThreshold4
end


/-! ## SharpLambertOld16For4 -/
section
-- SPDX-License-Identifier: Apache-2.0
/-
Numerical base-4 specialization adapted from lean/SharpLambertOld64.lean.
Simultaneous base substitution: original 64 becomes 16; original 16 becomes 4. The ratio 4 is unchanged.
The original proof is reused with attribution; this is not a new elliptic input.
The previous T16 sources and certificates are unchanged.
-/

/-
# The old base-16 condition fails at the Lambert4 order

This module preserves SharpLambertThreshold4 unchanged. It uses only the
elementary upper bound m! <= m^m, not an upper Stirling formula. The selected
order and reserve are the actual functions constructed in that module.
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.SharpLambertOld16For4

open Filter
open scoped Topology
open IntervalSums.SharpLambertThreshold4

noncomputable def decayRate : ℝ := Real.log 4 - 1

lemma decayRate_pos : 0 < decayRate := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold decayRate
  rw [hlog4]
  linarith [Real.log_two_gt_d9]

lemma Lambda_eq_Y_log (p : ℕ) (hL : 0 < Lambda p) :
    Lambda p = thresholdY p * (Real.log (thresholdY p) - Real.log 4 - 1) := by
  have hW : 0 < thresholdW p := (thresholdW_spec p hL).1
  have hYeq := thresholdY_eq p hL
  have hlog : Real.log (thresholdY p) = Real.log 4 + 1 + thresholdW p := by
    rw [hYeq, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  rw [hlog]
  have heq : Real.log 4 + 1 + thresholdW p - Real.log 4 - 1 = thresholdW p := by ring
  rw [heq]
  unfold thresholdY
  exact (div_mul_cancel₀ (Lambda p) (ne_of_gt hW)).symm

/-- A finite estimate for the rounding increment of t log t. -/
lemma rounding_log_increment_le (y x : ℝ) (hy : 1 ≤ y)
    (hyx : y ≤ x) (hxy : x ≤ y + 1) :
    x * Real.log x - y * Real.log y ≤ Real.log x + 1 := by
  have hypos : 0 < y := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlograt := Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
  rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hypos)] at hlograt
  have hmul := mul_le_mul_of_nonneg_left hlograt hypos.le
  have hcancel : y * (x / y - 1) = x - y := by field_simp [ne_of_gt hypos]
  rw [hcancel] at hmul
  have hsmall : (x - y) * Real.log x ≤ Real.log x := by
    nlinarith
  nlinarith

lemma finite_log_ratio_bound (p : ℕ) (hp : 3 ≤ p) (hL : 0 < Lambda p)
    (hY1 : 1 ≤ thresholdY p) :
    (order p : ℝ) * Real.log (order p : ℝ) -
        (order p : ℝ) * Real.log 16 - Lambda p ≤
      Real.log (order p : ℝ) + 1 - decayRate * (order p : ℝ) := by
  have hm : order p = Nat.ceil (thresholdY p) := by simp only [order, ite_eq_left hp]
  have hYm : thresholdY p ≤ (order p : ℝ) := by rw [hm]; exact Nat.le_ceil _
  have hmY : (order p : ℝ) ≤ thresholdY p + 1 := by
    rw [hm]
    exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ thresholdY p)).le
  have hdiff := rounding_log_increment_le (thresholdY p) (order p : ℝ) hY1 hYm hmY
  have hc : 0 ≤ Real.log 4 + 1 := by
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hscale := mul_le_mul_of_nonneg_right hYm hc
  have hlog16 : Real.log 16 = Real.log 4 + Real.log 4 := by
    rw [show (16 : ℝ) = 4 * 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [Lambda_eq_Y_log p hL, hlog16]
  unfold decayRate
  nlinarith

noncomputable def oldRatio (p : ℕ) : ℝ :=
  ((order p).factorial : ℝ) /
    ((16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)))

lemma oldRatio_le_exp_bound (p : ℕ) (hp : 3 ≤ p) (hL : 0 < Lambda p)
    (hY1 : 1 ≤ thresholdY p) :
    oldRatio p ≤ Real.exp 1 * (order p : ℝ) * Real.exp (-decayRate * (order p : ℝ)) := by
  have hYm : thresholdY p ≤ (order p : ℝ) := by
    simp only [order, ite_eq_left hp]
    exact Nat.le_ceil _
  have hmpos : (0 : ℝ) < (order p : ℝ) := by linarith
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hexp : Real.exp (Lambda p) = Real.log (p : ℝ) := by
    unfold Lambda
    exact Real.exp_log hlogp
  have hlog2p : Real.exp (Lambda p) ≤ Real.log (2 * (p : ℝ)) := by
    rw [hexp]
    apply Real.log_le_log (by linarith)
    linarith
  have hdenpos : 0 < (16 : ℝ) ^ order p * Real.exp (Lambda p) := by positivity
  have hdenpos' : 0 < (16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) := by
    have hlog2pos : 0 < Real.log (2 * (p : ℝ)) := lt_of_lt_of_le (Real.exp_pos _) hlog2p
    positivity
  have hfac : ((order p).factorial : ℝ) ≤ (order p : ℝ) ^ order p := by
    exact_mod_cast Nat.factorial_le_pow (order p)
  have hnumpos : 0 < (order p : ℝ) ^ order p := pow_pos hmpos _
  have hratio :
      (order p : ℝ) ^ order p / ((16 : ℝ) ^ order p * Real.exp (Lambda p)) ≤
        Real.exp (Real.log (order p : ℝ) + 1 - decayRate * (order p : ℝ)) := by
    rw [← Real.exp_log (div_pos hnumpos hdenpos)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div (ne_of_gt hnumpos) (ne_of_gt hdenpos),
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_pow,
      Real.log_exp]
    have h := finite_log_ratio_bound p hp hL hY1
    linarith
  have heq : Real.exp (Real.log (order p : ℝ) + 1 - decayRate * (order p : ℝ)) =
      Real.exp 1 * (order p : ℝ) * Real.exp (-decayRate * (order p : ℝ)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hmpos]
    rw [neg_mul]
    ring
  calc
    oldRatio p ≤ (order p : ℝ) ^ order p /
        ((16 : ℝ) ^ order p * Real.log (2 * (p : ℝ))) :=
      div_le_div_of_nonneg_right hfac hdenpos'.le
    _ ≤ (order p : ℝ) ^ order p / ((16 : ℝ) ^ order p * Real.exp (Lambda p)) :=
      div_le_div_of_nonneg_left hnumpos.le hdenpos
        (mul_le_mul_of_nonneg_left hlog2p (by positivity))
    _ ≤ Real.exp (Real.log (order p : ℝ) + 1 - decayRate * (order p : ℝ)) := hratio
    _ = Real.exp 1 * (order p : ℝ) * Real.exp (-decayRate * (order p : ℝ)) := heq

/-- At the actual Lambert4 order the old base-16 normalized factorial
tends to zero, on the full sequence of natural inputs. -/
theorem oldRatio_tendsto_zero : Tendsto oldRatio atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => x * Real.exp (-decayRate * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 decayRate decayRate_pos
  have hbound : Tendsto (fun p => Real.exp 1 * (order p : ℝ) *
      Real.exp (-decayRate * (order p : ℝ))) atTop (𝓝 0) := by
    have h := (hbase.comp order_tendsto_atTop).const_mul (Real.exp 1)
    simpa only [Function.comp_def, mul_assoc, mul_zero] using h
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with p hp
    unfold oldRatio
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      Lambda_tendsto_atTop.eventually (eventually_gt_atTop 0),
      thresholdY_tendsto_atTop.eventually (eventually_ge_atTop 1)] with p hp hL hY
    exact oldRatio_le_exp_bound p hp hL hY

/-- The very same reserve that satisfies the new4 condition eventually
fails the old16 condition. This is a literal negation of its eligibility. -/
theorem eventually_not_old_eligibility :
    ∀ᶠ p : ℕ in atTop,
      ¬ reserve p * (16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        ((order p).factorial : ℝ) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    reserve_tendsto_atTop.eventually (eventually_ge_atTop 1),
    oldRatio_tendsto_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with p hp hv hr
  intro hold
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlogpos : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos (by linarith)
  have hdenpos : 0 < (16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) := by positivity
  have hdiv : reserve p ≤ oldRatio p := by
    unfold oldRatio
    apply (le_div_iff₀ hdenpos).mpr
    simpa only [mul_assoc] using hold
  linarith

end IntervalSums.SharpLambertOld16For4
end


/-! ## FastLambertReserve4 -/
section
-- SPDX-License-Identifier: Apache-2.0
/-
Numerical base-4 specialization adapted from lambert/FastLambertReserve.lean.
Specialization of the independently verified square-root reserve proof to base 4.
The original proof is reused with attribution; this is not a new elliptic input.
The previous T16 sources and certificates are unchanged.
-/

-- SPDX-License-Identifier: Apache-2.0
/-
Square-root reserve for the existing Lambert-selected factorial4 order.
This is a numerical consequence of the existing Stirling threshold. It does
not improve the elliptic input or the exponential base 4.
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.FastLambertReserve4

open Filter
open scoped Topology
open SharpLambertThreshold4

noncomputable def reserve (p : ℕ) : ℝ := Real.sqrt (order p : ℝ)

noncomputable def halfReserve (p : ℕ) : ℝ := reserve p / 2

theorem reserve_nonneg (p : ℕ) : 0 ≤ reserve p := Real.sqrt_nonneg _

theorem reserve_tendsto_atTop : Tendsto reserve atTop atTop :=
  Real.tendsto_sqrt_atTop.comp order_tendsto_atTop

theorem halfReserve_tendsto_atTop : Tendsto halfReserve atTop atTop := by
  change Tendsto (fun p => reserve p / 2) atTop atTop
  simpa only [div_eq_mul_inv, mul_comm] using
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      reserve_tendsto_atTop

/-- Finite eligibility, with sqrt(m), not just sqrt(m)/2. -/
theorem factorial_eligibility (p : ℕ) (hp : 3 ≤ p) (hL : 0 < Lambda p) :
    reserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
      ((order p).factorial : ℝ) := by
  obtain ⟨hW, hWdef⟩ := thresholdW_spec p hL
  have hm : order p = Nat.ceil (Lambda p / thresholdW p) := by
    simp only [order, ite_eq_left hp, thresholdY]
  have hst := lambert_W_sufficient_threshold (Lambda p) (thresholdW p) hL hW hWdef
    (order p) hm
  have hst' : Real.sqrt (2 * Real.pi * (order p : ℝ)) *
      ((4 : ℝ) ^ order p * Real.exp (Lambda p)) ≤ ((order p).factorial : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hst
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
  have hlogpos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hexp : Real.exp (Lambda p) = Real.log (p : ℝ) := by
    unfold Lambda
    exact Real.exp_log hlogpos
  have hlog2p : Real.log (2 * (p : ℝ)) ≤ 2 * Real.exp (Lambda p) := by
    rw [hexp, Real.log_mul (by norm_num) (by linarith : (p : ℝ) ≠ 0)]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hpR
    linarith
  have hmnn : (0 : ℝ) ≤ (order p : ℝ) := by positivity
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hroot : 2 * reserve p ≤ Real.sqrt (2 * Real.pi * (order p : ℝ)) := by
    apply (Real.le_sqrt (mul_nonneg (by norm_num) (reserve_nonneg p)) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_right hpi hmnn
    have hs := Real.sq_sqrt hmnn
    dsimp only [reserve]
    nlinarith
  calc
    reserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        reserve p * (4 : ℝ) ^ order p * (2 * Real.exp (Lambda p)) :=
      mul_le_mul_of_nonneg_left hlog2p (mul_nonneg (reserve_nonneg p) (by positivity))
    _ = (2 * reserve p) * ((4 : ℝ) ^ order p * Real.exp (Lambda p)) := by ring
    _ ≤ Real.sqrt (2 * Real.pi * (order p : ℝ)) *
        ((4 : ℝ) ^ order p * Real.exp (Lambda p)) :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ ≤ ((order p).factorial : ℝ) := hst'

theorem eventually_factorial_eligibility :
    ∀ᶠ p : ℕ in atTop,
      reserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        ((order p).factorial : ℝ) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    Lambda_tendsto_atTop.eventually (eventually_gt_atTop 0)] with p hp hL
  exact factorial_eligibility p hp hL

theorem eventually_half_factorial_eligibility :
    ∀ᶠ p : ℕ in atTop,
      halfReserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        ((order p).factorial : ℝ) := by
  filter_upwards [eventually_factorial_eligibility,
    eventually_ge_atTop (1 : ℕ)] with p hfac hp
  have hreserve : halfReserve p ≤ reserve p := by
    dsimp only [halfReserve]
    linarith [reserve_nonneg p]
  have hlog : 0 ≤ Real.log (2 * (p : ℝ)) := by
    apply Real.log_nonneg
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hreserve (by positivity)) hlog).trans hfac

/-- Every fixed positive K permits the original Lambert order eventually. -/
theorem eventually_admissible (K : ℝ) (hK : 0 < K) :
    ∀ᶠ p : ℕ in atTop, 2 ≤ order p ∧
      (order p : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
      reserve p * (4 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        ((order p).factorial : ℝ) := by
  filter_upwards [order_tendsto_atTop.eventually (eventually_ge_atTop 2),
    eventually_order_le K hK, eventually_factorial_eligibility] with p hm hRange hfac
  exact ⟨by exact_mod_cast hm, hRange, hfac⟩

end IntervalSums.FastLambertReserve4
end


/-! ## Lambert4NumericalFinal -/
section
-- SPDX-License-Identifier: Apache-2.0
/-
Numerical input for the last theorem of this file.
It combines the actual constructed Lambert4 order, its square-root reserve,
eventual base-4 eligibility, and failure of the old base-16 condition.
-/



set_option autoImplicit false

namespace IntervalSums.Lambert4Numerical

open Filter
open scoped Topology
open SharpLambertThreshold4

/-- At the Lambert4 order, every diverging reserve eventually fails base16. -/
theorem eventually_not_base16 (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ p : ℕ in atTop,
      ¬ v p * (16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤
        ((order p).factorial : ℝ) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hv.eventually (eventually_ge_atTop 1),
    SharpLambertOld16For4.oldRatio_tendsto_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp hvp hr
  intro hold
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlogpos : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos (by linarith)
  have hdenpos : 0 < (16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) := by positivity
  have hdiv : v p ≤ SharpLambertOld16For4.oldRatio p := by
    unfold SharpLambertOld16For4.oldRatio
    apply (le_div_iff₀ hdenpos).mpr
    simpa only [mul_assoc] using hold
  linarith

/-- The complete numerical package, with no geometric or analytic premise. -/
theorem lambert4_numerical_complete (K : ℝ) (hK : 0 < K) :
    Tendsto (fun p => (order p : ℝ)) atTop atTop ∧
    Tendsto FastLambertReserve4.reserve atTop atTop ∧
    Tendsto (fun p => (order p : ℝ) / Lambda p) atTop (𝓝 0) ∧
    Tendsto SharpLambertOld16For4.oldRatio atTop (𝓝 0) ∧
    (∀ᶠ p : ℕ in atTop,
      2 ≤ order p ∧
      (order p : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
      FastLambertReserve4.reserve p * (4 : ℝ) ^ order p *
          Real.log (2 * (p : ℝ)) ≤ ((order p).factorial : ℝ) ∧
      ¬ FastLambertReserve4.reserve p * (16 : ℝ) ^ order p *
          Real.log (2 * (p : ℝ)) ≤ ((order p).factorial : ℝ)) := by
  refine ⟨order_tendsto_atTop, FastLambertReserve4.reserve_tendsto_atTop,
    order_div_Lambda_tendsto_zero, SharpLambertOld16For4.oldRatio_tendsto_zero, ?_⟩
  filter_upwards [FastLambertReserve4.eventually_admissible K hK,
    eventually_not_base16 FastLambertReserve4.reserve
      FastLambertReserve4.reserve_tendsto_atTop] with p hnew hold
  exact ⟨hnew.1, hnew.2.1, hnew.2.2, hold⟩

end IntervalSums.Lambert4Numerical
end


/-! ## LambertFour -/
section
-- SPDX-License-Identifier: Apache-2.0
-- Extends the T16 wrapper in Focus16LambertFinal.lean to the earlier Lambert order.


set_option autoImplicit false

namespace T4.Final

open EllipticCoverage IntervalSums
open IntervalSums.SharpLambertThreshold4
open Filter

/-- On one density-one set of good primes, both orders use the same
interval. The order m is the explicit Lambert order with base 4.
The base-16 test at that order eventually fails for every diverging reserve. -/
theorem theorem_lambert4_unconditional (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ p ∈ S, M4Core.IsGoodPrime A B p) ∧
      (∀ v : ℕ → ℝ, Tendsto v atTop atTop → ∀ᶠ p : ℕ in atTop,
        ¬ v p * (16 : ℝ) ^ order p * Real.log (2 * (p : ℝ)) ≤ ((order p).factorial : ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        let m := order p
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := M4Core.dilatedIntervalPoints A B p 1 Xp
        let r := m - 1
        (|(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
         |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
         1 - η ≤ M4Core.uniqueWordFraction F m ∧
         1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m) ∧
        (|(((Composition.mF F r).card : ℝ) / ((F.card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ η ∧
         1 - η ≤ M4Core.uniqueWordFraction F r ∧
         1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F r)) := by
  obtain ⟨S, hDensity, hGood, hAll⟩ :=
    theorem_factorial_unconditional_good_primes4 A B hΔ 1 (by norm_num)
      FastLambertReserve4.reserve FastLambertReserve4.reserve_tendsto_atTop
  refine ⟨S, hDensity, hGood, Lambert4Numerical.eventually_not_base16, ?_⟩
  intro η hη
  obtain ⟨P₀, hP₀⟩ := hAll η hη
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.1
    (FastLambertReserve4.eventually_admissible 1 (by norm_num))
  refine ⟨max P₀ P₁, ?_⟩
  intro p hp hpLow hpPrime
  let _ : Fact p.Prime := hpPrime
  have hp₀ : P₀ ≤ p := (le_max_left P₀ P₁).trans hpLow
  have hp₁ : P₁ ≤ p := (le_max_right P₀ P₁).trans hpLow
  obtain ⟨hm, hRange, hFactorial⟩ := hP₁ p hp₁
  obtain ⟨_, hFull, hPrev⟩ := hP₀ p hp hp₀ hpPrime
  exact ⟨hFull (order p) hm hRange hFactorial, hPrev (order p) hm hRange⟩

end T4.Final
end
