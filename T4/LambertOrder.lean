-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib

@[expose] public section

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
