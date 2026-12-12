-- SPDX-License-Identifier: Apache-2.0
module

public import T4.FactorialTails
public import T4.IntervalEndpoints

@[expose] public section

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
