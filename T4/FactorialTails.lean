-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib

@[expose] public section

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
