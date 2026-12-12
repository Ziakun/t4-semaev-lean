-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib

@[expose] public section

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
