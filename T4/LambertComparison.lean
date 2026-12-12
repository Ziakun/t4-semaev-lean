-- SPDX-License-Identifier: Apache-2.0
module

public import T4.LambertOrder

@[expose] public section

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
