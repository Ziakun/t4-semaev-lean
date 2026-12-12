-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib

@[expose] public section
open Filter Real

namespace EllipticCoverage.M4Core

noncomputable def X_minus (P m : ℕ) : ℕ := Nat.floor ((P : ℝ) ^ (1 / (m : ℝ)))
noncomputable def X_plus (P m : ℕ) : ℕ := Nat.floor (((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)))

lemma eventually_log_rpow_le_rpow_inv_log (K D : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
        (Real.log (2 * (P : ℝ))) ^ D ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  let Dp : ℝ := max D 0
  have hDp : 0 ≤ Dp := le_max_right _ _
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hsmall : (fun P : ℕ => Real.log (Real.log (2 * (P : ℝ))) ^ (2 : ℝ))
      =o[atTop] T := by
    simpa only [Function.comp_def, T, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto hT
  have hc : 0 < 1 / (4 * (K * Dp + 1)) := by positivity
  filter_upwards [hsmall.def hc, hT.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with P hb hT1 hP
  intro m hm hRange
  have hTpos : 0 < T P := by linarith
  have hlogTpos : 0 < Real.log (T P) := Real.log_pos hT1
  have hmpos : 0 < (m : ℝ) := by positivity
  have hdenpos : 0 < K * Real.log (T P) := mul_pos hK hlogTpos
  have hinv : 1 / (K * Real.log (T P)) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmpos hRange
  have hbase : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hmono : (P : ℝ) ^ (1 / (K * Real.log (T P))) ≤ (P : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase hinv
  have hDle : (T P) ^ D ≤ (T P) ^ Dp :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hT1) (le_max_left _ _)
  have hb' : (Real.log (T P)) ^ 2 ≤ (1 / (4 * (K * Dp + 1))) * T P := by
    have h1 : ‖(Real.log (T P)) ^ 2‖ = (Real.log (T P)) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (T P)))]
    have h2 : ‖T P‖ = T P := by rw [Real.norm_eq_abs, abs_of_pos hTpos]
    simpa [h1, h2] using hb
  have hconst : K * Dp * (1 / (4 * (K * Dp + 1))) ≤ 1 / 4 := by
    have hnum : 0 ≤ K * Dp := mul_nonneg hK.le hDp
    have hden : 0 < 4 * (K * Dp + 1) := by positivity
    rw [mul_one_div]
    rw [div_le_iff₀ hden]
    nlinarith
  have hlogP : Real.log (P : ℝ) = T P - Real.log 2 := by
    have h : T P = Real.log 2 + Real.log (P : ℝ) := by
      dsimp [T]
      rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hquarter : T P / 4 ≤ Real.log (P : ℝ) := by
    rw [hlogP]
    nlinarith [Real.log_two_lt_d9, hT1]
  have hKsq : K * Dp * (Real.log (T P)) ^ 2 ≤ Real.log (P : ℝ) := by
    have h1 : K * Dp * (Real.log (T P)) ^ 2 ≤ K * Dp * ((1 / (4 * (K * Dp + 1))) * T P) := by
      gcongr
    have h2 : K * Dp * ((1 / (4 * (K * Dp + 1))) * T P) ≤ (1 / 4) * T P := by
      calc K * Dp * ((1 / (4 * (K * Dp + 1))) * T P)
          = (K * Dp * (1 / (4 * (K * Dp + 1)))) * T P := by ring
        _ ≤ (1 / 4) * T P := by gcongr
    linarith
  have hstep : (T P) ^ Dp ≤ (P : ℝ) ^ (1 / (K * Real.log (T P))) := by
    rw [← Real.exp_log (by positivity : 0 < (T P) ^ Dp),
      ← Real.exp_log (by positivity : 0 < (P : ℝ) ^ (1 / (K * Real.log (T P))))]
    apply Real.exp_le_exp.mpr
    rw [Real.log_rpow hTpos, Real.log_rpow (by positivity : 0 < (P : ℝ))]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hdenpos]
    have : Dp * Real.log (T P) * (K * Real.log (T P)) = K * Dp * (Real.log (T P)) ^ 2 := by ring
    rw [this]
    exact hKsq
  exact hDle.trans (hstep.trans hmono)

lemma eventually_const_mul_log_rpow_le_X_minus
    (K C D : ℝ) (hK : 0 < K) (_hC : 0 ≤ C) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          C * (Real.log (2 * (P : ℝ))) ^ D ≤ (X_minus P m : ℝ) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hcore := eventually_log_rpow_le_rpow_inv_log K (D + 1) hK
  have hcore1 := eventually_log_rpow_le_rpow_inv_log K 1 hK
  filter_upwards [hcore, hcore1,
    hT.eventually (eventually_ge_atTop (max 2 (max 1 (2 * C)))),
    eventually_ge_atTop (1 : ℕ)] with P hcore hcore1 hTbig hP
  intro m hm hrange
  have hTpos : 0 < T P := by
    have : (2 : ℝ) ≤ T P := le_trans (le_max_left _ _) hTbig
    linarith
  have hDnonneg : 0 ≤ (T P) ^ D := Real.rpow_nonneg hTpos.le D
  have h2C : 2 * C ≤ T P := by
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTbig
  have hCT : (2 * C) * (T P) ^ D ≤ (T P) ^ (D + 1) := by
    rw [Real.rpow_add hTpos D 1, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left h2C hDnonneg]
  have hCP : (2 * C) * (T P) ^ D ≤ (P : ℝ) ^ (1 / (m : ℝ)) :=
    hCT.trans (hcore m hm hrange)
  have hTle : T P ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
    simpa [Real.rpow_one] using hcore1 m hm hrange
  have hb2 : 2 ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
    have h2T : (2 : ℝ) ≤ T P := by
      exact le_trans (le_max_left _ _) hTbig
    exact h2T.trans hTle
  have hhalf : C * (T P) ^ D ≤ (P : ℝ) ^ (1 / (m : ℝ)) - 1 := by
    nlinarith [hCP, _hC, hDnonneg]
  have hfloor : (P : ℝ) ^ (1 / (m : ℝ)) - 1 < (X_minus P m : ℝ) := by
    have := Nat.lt_floor_add_one ((P : ℝ) ^ (1 / (m : ℝ)))
    rw [X_minus]
    linarith
  linarith

end EllipticCoverage.M4Core

namespace EllipticCoverage.M4Core

lemma eventually_dilation_admissible (K L : ℝ) (hK : 0 < K) (_hL : 0 ≤ L) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ (Real.log (2 * (P : ℝ))) ^ L →
            (u : ℝ) ^ 2 ≤ (X_minus P m : ℝ) ∧ X_plus P m < P := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hlow := eventually_const_mul_log_rpow_le_X_minus K 1 (2 * L) hK (by norm_num)
  filter_upwards [hlow, hT.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (4 : ℕ), eventually_ge_atTop (1 : ℕ)] with P hlow hT1 hP4 hP1
  intro m hm hrange u hu hule
  have hTpos : 0 < T P := lt_of_lt_of_le zero_lt_one hT1
  have hTnonneg : 0 ≤ T P := hTpos.le
  have hTLnonneg : 0 ≤ (T P) ^ L := Real.rpow_nonneg hTnonneg L
  have hu2 : (u : ℝ) ^ 2 ≤ ((T P) ^ L) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hule 2
  have hpow : ((T P) ^ L) ^ 2 = (T P) ^ (2 * L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTnonneg]
    congr 1
    ring
  have hlow' : (T P) ^ (2 * L) ≤ (X_minus P m : ℝ) := by
    simpa using hlow m hm hrange
  constructor
  · calc (u : ℝ) ^ 2 ≤ ((T P) ^ L) ^ 2 := hu2
      _ = (T P) ^ (2 * L) := hpow
      _ ≤ (X_minus P m : ℝ) := hlow'
  · have hXle : (X_plus P m : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
      rw [X_plus]
      exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hbase : 1 ≤ ((2 * P : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ 2 * P := by omega
      exact_mod_cast this
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hfrac : 1 / (m : ℝ) ≤ 1 / (2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hm2
    have hmono : ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) ≤
        ((2 * P : ℕ) : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hbase hfrac
    have hsqrt : ((2 * P : ℕ) : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt ((2 * P : ℕ) : ℝ) := by
      rw [Real.sqrt_eq_rpow]
    have hPsq : ((2 * P : ℕ) : ℝ) < (P : ℝ) ^ 2 := by
      have h4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP4
      have hcast : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
      rw [hcast]
      nlinarith
    have hsqrtlt : Real.sqrt ((2 * P : ℕ) : ℝ) < (P : ℝ) :=
      (Real.sqrt_lt' (by exact_mod_cast (by omega : 0 < P))).2 hPsq
    have : (X_plus P m : ℝ) < (P : ℝ) := by
      calc (X_plus P m : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) := hXle
        _ ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (2 : ℝ)) := hmono
        _ = Real.sqrt ((2 * P : ℕ) : ℝ) := hsqrt
        _ < (P : ℝ) := hsqrtlt
    exact_mod_cast this

end EllipticCoverage.M4Core

namespace EllipticCoverage.M4Core

lemma eventually_Sixteen_pow_le_X_minus (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          (16 : ℝ) ^ (m + 1) ≤ (X_minus P m : ℝ) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  let D : ℝ := 4 * K * Real.log 2 + 1
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hlow := eventually_const_mul_log_rpow_le_X_minus K 1 D hK (by norm_num)
  have hlogT : Tendsto (fun P : ℕ => Real.log (T P)) atTop atTop :=
    Real.tendsto_log_atTop.comp hT
  filter_upwards [hlow, hT.eventually (eventually_ge_atTop (4 * Real.log 2)),
    hT.eventually (eventually_gt_atTop 0),
    hlogT.eventually (eventually_ge_atTop (4 * Real.log 2))] with P hlow hTbig hTpos hlogbig
  intro m hm hrange
  have hlogTpos : 0 < Real.log (T P) := Real.log_pos (by
    have h2 : (2 : ℝ) ≤ T P := by
      nlinarith [Real.log_two_gt_d9]
    linarith)
  have h16exp : (16 : ℝ) ^ (m + 1) = Real.exp (((m : ℝ) + 1) * Real.log 16) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16)]
    congr 1
    push_cast
    ring
  have hTD : (T P) ^ D = Real.exp (D * Real.log (T P)) := by
    rw [Real.rpow_def_of_pos hTpos, mul_comm]
  have h16le : (16 : ℝ) ^ (m + 1) ≤ (T P) ^ D := by
    rw [h16exp, hTD]
    apply Real.exp_le_exp.mpr
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    rw [hlog16]
    have hm1 : (m : ℝ) + 1 ≤ K * Real.log (T P) + 1 := by linarith
    have hexp_le : ((m : ℝ) + 1) * (4 * Real.log 2) ≤
        (K * Real.log (T P) + 1) * (4 * Real.log 2) := by
      gcongr
    have hfinal : (K * Real.log (T P) + 1) * (4 * Real.log 2) ≤ D * Real.log (T P) := by
      dsimp [D]
      nlinarith [hlogbig, hlogTpos]
    linarith
  exact h16le.trans (by simpa using hlow m hm hrange)

end EllipticCoverage.M4Core

namespace EllipticCoverage.M4Core

lemma eventually_two_mul_add_one_le_quarter_X_minus (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          (2 * ((m : ℝ) + 1)) ≤ (1 / 4) * (X_minus P m : ℝ) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hlow := eventually_const_mul_log_rpow_le_X_minus K 1 1 hK (by norm_num)
  have hsmall : (fun P : ℕ => Real.log (T P)) =o[atTop] T := by
    simpa [T, Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto hT
  have hc : 0 < 1 / (16 * K) := by positivity
  filter_upwards [hlow, hsmall.def hc,
    hT.eventually (eventually_ge_atTop (16 : ℝ)),
    hT.eventually (eventually_gt_atTop 0)] with P hlow hb hT16 hTpos
  intro m hm hrange
  have hlogTnonneg : 0 ≤ Real.log (T P) := Real.log_nonneg (by linarith)
  have hb' : Real.log (T P) ≤ (1 / (16 * K)) * T P := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlogTnonneg, abs_of_pos hTpos] using hb
  have hKlog : K * Real.log (T P) ≤ T P / 16 := by
    have hmul := mul_le_mul_of_nonneg_left hb' hK.le
    calc K * Real.log (T P) ≤ K * ((1 / (16 * K)) * T P) := hmul
      _ = T P / 16 := by
        field_simp [ne_of_gt hK]
  have hm1 : (m : ℝ) + 1 ≤ K * Real.log (T P) + 1 := by linarith
  have hTlow : (2 : ℝ) ≤ T P / 8 := by linarith
  have hbound : 2 * ((m : ℝ) + 1) ≤ T P / 4 := by nlinarith
  have hTX : T P ≤ (X_minus P m : ℝ) := by
    simpa using hlow m hm hrange
  nlinarith

end EllipticCoverage.M4Core

namespace EllipticCoverage.M4Core

lemma ratio_bound_of_large_X_minus (P m : ℕ) (hm : 2 ≤ m)
    (hq : 2 * ((m : ℝ) + 1) ≤ (1 / 4) * (X_minus P m : ℝ)) :
    (((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ (2 * (m + 1)) ≤ 16) := by
  let x : ℝ := (P : ℝ) ^ (1 / (m : ℝ))
  let b : ℝ := (X_minus P m : ℝ)
  let a : ℝ := (X_plus P m : ℝ)
  let n : ℕ := 2 * (m + 1)
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hncast : (n : ℝ) = 2 * ((m : ℝ) + 1) := by
    dsimp [n]
    push_cast
    ring
  have hbquarter : (n : ℝ) ≤ (1 / 4) * b := by
    simpa [hncast, b] using hq
  have hbpos : 0 < b := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      dsimp [n]
      positivity
    nlinarith
  have hxnonneg : 0 ≤ x := by
    dsimp [x]
    exact Real.rpow_nonneg (by positivity) _
  have hb_le_x : b ≤ x := by
    dsimp [b, x, X_minus]
    exact Nat.floor_le hxnonneg
  have hx_lt_b1 : x < b + 1 := by
    dsimp [b, x, X_minus]
    exact Nat.lt_floor_add_one _
  have hxb : x / b ≤ 1 + 1 / b := by
    rw [div_le_iff₀ hbpos]
    field_simp [ne_of_gt hbpos]
    nlinarith
  have hXplus : a ≤ (2 : ℝ) ^ (1 / (m : ℝ)) * x := by
    have hle : a ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
      dsimp [a, X_plus]
      exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hcast : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
    have hmulrpow : ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) =
        (2 : ℝ) ^ (1 / (m : ℝ)) * x := by
      rw [hcast]
      dsimp [x]
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact hle.trans_eq hmulrpow
  have hratio : a / b ≤ (2 : ℝ) ^ (1 / (m : ℝ)) * (1 + 1 / b) := by
    calc a / b ≤ ((2 : ℝ) ^ (1 / (m : ℝ)) * x) / b := by gcongr
      _ = (2 : ℝ) ^ (1 / (m : ℝ)) * (x / b) := by ring
      _ ≤ (2 : ℝ) ^ (1 / (m : ℝ)) * (1 + 1 / b) := by gcongr
  have hrationonneg : 0 ≤ a / b := by positivity
  have hraise : (a / b) ^ n ≤ ((2 : ℝ) ^ (1 / (m : ℝ)) * (1 + 1 / b)) ^ n :=
    pow_le_pow_left₀ hrationonneg hratio n
  have hfirst : ((2 : ℝ) ^ (1 / (m : ℝ))) ^ n ≤ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (1 / (m : ℝ)) * (n : ℝ) ≤ 3 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [hncast]
      field_simp [ne_of_gt hmpos]
      nlinarith
    calc (2 : ℝ) ^ ((1 / (m : ℝ)) * (n : ℝ)) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 8 := by norm_num
  have hsecond : (1 + 1 / b) ^ n ≤ 2 := by
    have hprod := Real.prod_one_add_le_exp_sum (Finset.range n)
      (f := fun _ : ℕ => 1 / b) (fun _ => by positivity)
    have hprod' : (1 + 1 / b) ^ n ≤ Real.exp ((n : ℝ) * (1 / b)) := by
      simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
        mul_comm, mul_left_comm, mul_assoc] using hprod
    have hnb : (n : ℝ) * (1 / b) ≤ 1 / 4 := by
      rw [mul_one_div]
      rw [div_le_iff₀ hbpos]
      nlinarith
    have hexp_le : Real.exp ((n : ℝ) * (1 / b)) ≤ Real.exp (1 / 4) :=
      Real.exp_le_exp.mpr hnb
    have hquarter_exp : Real.exp (1 / 4) ≤ 2 := by
      have hlog2 : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h := Real.exp_lt_exp.mpr hlog2
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h.le
    exact hprod'.trans (hexp_le.trans hquarter_exp)
  have hmul : ((2 : ℝ) ^ (1 / (m : ℝ)) * (1 + 1 / b)) ^ n =
      ((2 : ℝ) ^ (1 / (m : ℝ))) ^ n * (1 + 1 / b) ^ n := by
    rw [mul_pow]
  calc (a / b) ^ n ≤ ((2 : ℝ) ^ (1 / (m : ℝ)) * (1 + 1 / b)) ^ n := hraise
    _ = ((2 : ℝ) ^ (1 / (m : ℝ))) ^ n * (1 + 1 / b) ^ n := hmul
    _ ≤ 8 * 2 := by gcongr
    _ = 16 := by norm_num

end EllipticCoverage.M4Core

namespace EllipticCoverage.M4Core

lemma eventually_X_minus_superpolylog (K D : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          (Real.log (2 * (P : ℝ))) ^ D ≤ (X_minus P m : ℝ) := by
  simpa using eventually_const_mul_log_rpow_le_X_minus K 1 D hK (by norm_num)

lemma eventually_exp_div_log_le_X_minus (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          Real.exp (Real.log (2 * (P : ℝ)) /
            (4 * K * Real.log (Real.log (2 * (P : ℝ))))) ≤ (X_minus P m : ℝ) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hsmall : (fun P : ℕ => Real.log (T P)) =o[atTop] T := by
    simpa [T, Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto hT
  have hc : 0 < 1 / (8 * K) := by positivity
  filter_upwards [hsmall.def hc, hT.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with P hb hT2 hP1
  intro m hm hrange
  have hTpos : 0 < T P := by linarith
  have hlogTpos : 0 < Real.log (T P) := Real.log_pos (by linarith)
  have hlogTnonneg : 0 ≤ Real.log (T P) := hlogTpos.le
  have hb' : Real.log (T P) ≤ (1 / (8 * K)) * T P := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlogTnonneg, abs_of_pos hTpos] using hb
  have hdenKpos : 0 < K * Real.log (T P) := mul_pos hK hlogTpos
  have hdenpos : 0 < 4 * K * Real.log (T P) := by positivity
  have hmK : (m : ℝ) ≤ K * Real.log (T P) := by simpa [T] using hrange
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogP : Real.log (P : ℝ) = T P - Real.log 2 := by
    have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (by omega : 0 < P))
    dsimp [T]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hPne]
    ring
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogPge : T P / 2 ≤ Real.log (P : ℝ) := by
    rw [hlogP]
    linarith
  have hinv : 1 / (K * Real.log (T P)) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmpos hmK
  have hprod : T P / (2 * K * Real.log (T P)) ≤
      Real.log (P : ℝ) / (m : ℝ) := by
    have hmul := mul_le_mul hlogPge hinv
      (by positivity : 0 ≤ 1 / (K * Real.log (T P)))
      (by positivity : 0 ≤ Real.log (P : ℝ))
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * K * Real.log (T P)) hmpos]
    nlinarith [hmul]
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hpowe : Real.exp (T P / (2 * K * Real.log (T P))) ≤
      (P : ℝ) ^ (1 / (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hPpos]
    apply Real.exp_le_exp.mpr
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hprod
  let s : ℝ := T P / (4 * K * Real.log (T P))
  have hs2 : 2 ≤ s := by
    have h8 : 8 * K * Real.log (T P) ≤ T P := by
      have hmul := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 8 * K)
      field_simp [ne_of_gt hK] at hmul ⊢
      linarith
    dsimp [s]
    rw [le_div_iff₀ hdenpos]
    nlinarith [h8]
  have hE2 : (2 : ℝ) ≤ Real.exp s :=
    (by nlinarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
      (Real.exp_le_exp.mpr hs2)
  have hs_eq : 2 * s = T P / (2 * K * Real.log (T P)) := by
    dsimp [s]
    field_simp [ne_of_gt hdenpos, ne_of_gt hdenKpos]
    ring
  have hsq : (Real.exp s) ^ 2 = Real.exp (T P / (2 * K * Real.log (T P))) := by
    rw [← Real.exp_nat_mul]
    congr 1
  have hPge : 2 * Real.exp s ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
    have hsqle : (Real.exp s) ^ 2 ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
      simpa [hsq] using hpowe
    nlinarith [hE2, hsqle]
  have hfloor_gt : (P : ℝ) ^ (1 / (m : ℝ)) - 1 < (X_minus P m : ℝ) := by
    have := Nat.lt_floor_add_one ((P : ℝ) ^ (1 / (m : ℝ)))
    rw [X_minus]
    linarith
  have hPge4 : (4 : ℝ) ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by nlinarith
  have hhalf : (P : ℝ) ^ (1 / (m : ℝ)) / 2 < (X_minus P m : ℝ) := by linarith
  have hEhalf : Real.exp s ≤ (P : ℝ) ^ (1 / (m : ℝ)) / 2 := by linarith
  exact hEhalf.trans hhalf.le

end EllipticCoverage.M4Core

namespace EllipticCoverage.M4Core

lemma eventually_two_mul_pow_mul_X_minus_rpow_le_exp_neg (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          ((2 * (m : ℝ)) ^ (2 * m)) *
            (X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤
              Real.exp (-(Real.log (2 * (P : ℝ)) /
                (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 96)) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hcube : (fun P : ℕ => (Real.log (T P)) ^ 3) =o[atTop] T := by
    simpa [T, Function.comp_def] using
      (isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto hT
  have hc : 0 < 1 / (1536 * K ^ 3) := by positivity
  filter_upwards [hcube.def hc, eventually_exp_div_log_le_X_minus K hK,
    hT.eventually (eventually_gt_atTop (1 : ℝ)),
    hT.eventually (eventually_gt_atTop 0)] with P hcube hstrong hT1 hTpos
  intro m hm hrange
  let L : ℝ := Real.log (T P)
  have hLpos : 0 < L := by dsimp [L]; exact Real.log_pos hT1
  have hLnonneg : 0 ≤ L := hLpos.le
  have hcube' : L ^ 3 ≤ (1 / (1536 * K ^ 3)) * T P := by
    simpa [L, Real.norm_eq_abs, abs_pow, abs_of_nonneg hLnonneg,
      abs_of_pos hTpos] using hcube
  have h1536 : 1536 * K ^ 3 * L ^ 3 ≤ T P := by
    have hmul := mul_le_mul_of_nonneg_left hcube' (by positivity : 0 ≤ 1536 * K ^ 3)
    have hright : 1536 * K ^ 3 * ((1 / (1536 * K ^ 3)) * T P) = T P := by
      field_simp [ne_of_gt hK]
    nlinarith [hmul, hright]
  have hmK : (m : ℝ) ≤ K * L := by simpa [L, T] using hrange
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ 2 * K * L := by
    have hle : Real.log (2 * (m : ℝ)) ≤ 2 * (m : ℝ) :=
      Real.log_le_self (by positivity : 0 ≤ 2 * (m : ℝ))
    nlinarith
  let s : ℝ := T P / (4 * K * L)
  have hden : 0 < 384 * K * L := by positivity
  have hs96 : 4 * K ^ 2 * L ^ 2 ≤ s / 96 := by
    have hdiv : 4 * K ^ 2 * L ^ 2 ≤ T P / (384 * K * L) := by
      rw [le_div_iff₀ hden]
      nlinarith [h1536]
    have hs_eq : s / 96 = T P / (384 * K * L) := by
      dsimp [s]
      field_simp [ne_of_gt hden, ne_of_gt hLpos, ne_of_gt hK]
      ring
    rwa [hs_eq]
  have harg : (2 * (m : ℝ)) * Real.log (2 * (m : ℝ)) ≤ s / 96 := by
    have h2m2 : (2 * (m : ℝ)) * Real.log (2 * (m : ℝ)) ≤ 4 * K ^ 2 * L ^ 2 := by
      have h2m : 0 ≤ 2 * (m : ℝ) := by positivity
      have hmul := mul_le_mul (by nlinarith : 2 * (m : ℝ) ≤ 2 * K * L) hlog2m
        (Real.log_nonneg (by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith)) (by nlinarith [hK, hLpos])
      nlinarith [hmul]
    exact h2m2.trans hs96
  have hmpos : 0 < (m : ℝ) := by positivity
  have hbasepos : 0 < 2 * (m : ℝ) := by positivity
  have hbig : (2 * (m : ℝ)) ^ (2 * m) ≤ Real.exp (s / 96) := by
    have hlogpow : Real.log ((2 * (m : ℝ)) ^ (2 * m)) =
        (2 * m : ℝ) * Real.log (2 * (m : ℝ)) := by
      rw [Real.log_pow]
      push_cast
      ring
    calc (2 * (m : ℝ)) ^ (2 * m)
        = Real.exp (Real.log ((2 * (m : ℝ)) ^ (2 * m))) := by
          rw [Real.exp_log (pow_pos hbasepos _)]
      _ = Real.exp ((2 * (m : ℝ)) * Real.log (2 * (m : ℝ))) := by rw [hlogpow]
      _ ≤ Real.exp (s / 96) := Real.exp_le_exp.mpr harg
  have hstrong' : Real.exp s ≤ (X_minus P m : ℝ) := by
    simpa [s, L, T] using hstrong m hm hrange
  have hXpos : 0 < (X_minus P m : ℝ) := lt_of_lt_of_le (Real.exp_pos s) hstrong'
  have hsmall : (X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤ Real.exp (-(s / 48)) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos s) hstrong' (by norm_num : -(1 / 48 : ℝ) ≤ 0)
    calc (X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤ (Real.exp s) ^ (-(1 / 48 : ℝ)) := h
      _ = Real.exp (-(s / 48)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp]
        congr 1
        ring
  calc ((2 * (m : ℝ)) ^ (2 * m)) * (X_minus P m : ℝ) ^ (-(1 / 48 : ℝ))
      ≤ Real.exp (s / 96) * Real.exp (-(s / 48)) := by gcongr
    _ = Real.exp (-(s / 96)) := by
      rw [← Real.exp_add]
      congr 1
      ring

lemma eventually_two_mul_pow_mul_X_minus_rpow_le_one (K : ℝ) (hK : 0 < K) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          ((2 * (m : ℝ)) ^ (2 * m)) *
            (X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤ 1 := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_two_mul_pow_mul_X_minus_rpow_le_exp_neg K hK,
    hT.eventually (eventually_gt_atTop (1 : ℝ))] with P h hT1
  intro m hm hrange
  have hbound := h m hm hrange
  have hLpos : 0 < Real.log (T P) := Real.log_pos hT1
  have hdenpos : 0 < 4 * K * Real.log (T P) := by positivity
  have hnonneg : 0 ≤ T P / (4 * K * Real.log (T P)) / 96 := by positivity
  have hexp : Real.exp (-(T P / (4 * K * Real.log (T P)) / 96)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
  exact hbound.trans hexp

end EllipticCoverage.M4Core

namespace EllipticCoverage.M4Core

lemma eventually_exp_mul_log_div_X_minus_le_exp_neg (K C : ℝ) (hK : 0 < K) (hC : 0 ≤ C) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          Real.exp (C * (m : ℝ) * Real.log (m : ℝ)) / (X_minus P m : ℝ) ≤
            Real.exp (-(Real.log (2 * (P : ℝ)) /
              (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / 2)) := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  by_cases hC0 : C = 0
  · subst C
    filter_upwards [eventually_exp_div_log_le_X_minus K hK,
      hT.eventually (eventually_gt_atTop (1 : ℝ))] with P hstrong hT1
    intro m hm hrange
    let L : ℝ := Real.log (T P)
    have hLpos : 0 < L := by dsimp [L]; exact Real.log_pos hT1
    have hstrong' : Real.exp (T P / (4 * K * L)) ≤ (X_minus P m : ℝ) := by
      simpa [L, T] using hstrong m hm hrange
    have hsnonneg : 0 ≤ T P / (4 * K * L) := by positivity
    have hXinv : 1 / (X_minus P m : ℝ) ≤
        Real.exp (-(T P / (4 * K * L) / 2)) := by
      calc 1 / (X_minus P m : ℝ)
          ≤ 1 / Real.exp (T P / (4 * K * L)) :=
            one_div_le_one_div_of_le (Real.exp_pos _) hstrong'
        _ = Real.exp (-(T P / (4 * K * L))) := by
            rw [one_div, Real.exp_neg]
        _ ≤ Real.exp (-(T P / (4 * K * L) / 2)) := by
            apply Real.exp_le_exp.mpr
            linarith
    simpa [L, T] using hXinv
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hcube : (fun P : ℕ => (Real.log (T P)) ^ 3) =o[atTop] T := by
      simpa [T, Function.comp_def] using
        (isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto hT
    have hc : 0 < 1 / (8 * C * K ^ 3) := by positivity
    filter_upwards [hcube.def hc, eventually_exp_div_log_le_X_minus K hK,
      hT.eventually (eventually_gt_atTop (1 : ℝ)),
      hT.eventually (eventually_gt_atTop 0)] with P hcube hstrong hT1 hTpos
    intro m hm hrange
    let L : ℝ := Real.log (T P)
    have hLpos : 0 < L := by dsimp [L]; exact Real.log_pos hT1
    have hLnonneg : 0 ≤ L := hLpos.le
    have hcube' : L ^ 3 ≤ (1 / (8 * C * K ^ 3)) * T P := by
      simpa [L, Real.norm_eq_abs, abs_pow, abs_of_nonneg hLnonneg,
        abs_of_pos hTpos] using hcube
    have h8 : 8 * C * K ^ 3 * L ^ 3 ≤ T P := by
      have hmul := mul_le_mul_of_nonneg_left hcube' (by positivity : 0 ≤ 8 * C * K ^ 3)
      have hright : 8 * C * K ^ 3 * ((1 / (8 * C * K ^ 3)) * T P) = T P := by
        field_simp [ne_of_gt hCpos, ne_of_gt hK]
      nlinarith [hmul, hright]
    have hmK : (m : ℝ) ≤ K * L := by simpa [L, T] using hrange
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := Real.log_le_self (by positivity)
    have hnum_arg : C * (m : ℝ) * Real.log (m : ℝ) ≤ T P / (8 * K * L) := by
      have hCmlogm : C * (m : ℝ) * Real.log (m : ℝ) ≤ C * K ^ 2 * L ^ 2 := by
        have hmlogm : (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hlogm hmpos.le
        have hm2le : (m : ℝ) * (m : ℝ) ≤ (K * L) * (K * L) := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)) hmK 2
          simpa [pow_two] using this
        have h1 := mul_le_mul_of_nonneg_left hmlogm hCpos.le
        have h2 := mul_le_mul_of_nonneg_left hm2le hCpos.le
        nlinarith [h1, h2]
      have hs : C * K ^ 2 * L ^ 2 ≤ T P / (8 * K * L) := by
        rw [le_div_iff₀ (by positivity : 0 < 8 * K * L)]
        nlinarith [h8]
      simpa using hCmlogm.trans hs
    have hnum : Real.exp (C * (m : ℝ) * Real.log (m : ℝ)) ≤
        Real.exp (T P / (8 * K * L)) := Real.exp_le_exp.mpr hnum_arg
    have hstrong' : Real.exp (T P / (4 * K * L)) ≤ (X_minus P m : ℝ) := by
      simpa [L, T] using hstrong m hm hrange
    have hdenpos : 0 < (X_minus P m : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hstrong'
    have hratio : Real.exp (C * (m : ℝ) * Real.log (m : ℝ)) / (X_minus P m : ℝ) ≤
        Real.exp (-(T P / (4 * K * L) / 2)) := by
      rw [div_le_iff₀ hdenpos]
      calc Real.exp (C * (m : ℝ) * Real.log (m : ℝ))
          ≤ Real.exp (T P / (8 * K * L)) := hnum
        _ = Real.exp (-(T P / (4 * K * L) / 2)) *
              Real.exp (T P / (4 * K * L)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-(T P / (4 * K * L) / 2)) * (X_minus P m : ℝ) :=
            mul_le_mul_of_nonneg_left hstrong' (Real.exp_pos _).le
    simpa [L, T] using hratio

lemma eventually_exp_mul_log_div_X_minus_le_one (K C : ℝ) (hK : 0 < K) (hC : 0 ≤ C) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ))) →
          Real.exp (C * (m : ℝ) * Real.log (m : ℝ)) / (X_minus P m : ℝ) ≤ 1 := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exp_mul_log_div_X_minus_le_exp_neg K C hK hC,
    hT.eventually (eventually_gt_atTop (1 : ℝ))] with P h hT1
  intro m hm hrange
  have hbound := h m hm hrange
  have hLpos : 0 < Real.log (T P) := Real.log_pos hT1
  have hdenpos : 0 < 4 * K * Real.log (T P) := by positivity
  have hnonneg : 0 ≤ T P / (4 * K * Real.log (T P)) / 2 := by positivity
  have hexp : Real.exp (-(T P / (4 * K * Real.log (T P)) / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
  exact hbound.trans hexp

lemma tendsto_log_div_log_atTop (K : ℝ) (hK : 0 < K) :
    Tendsto (fun P : ℕ =>
      Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ))))) atTop atTop := by
  let T : ℕ → ℝ := fun P => Real.log (2 * (P : ℝ))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hlog : (fun P : ℕ => Real.log (T P)) =o[atTop] T := by
    simpa [T, Function.comp_def] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hT
  rw [tendsto_atTop]
  intro b
  let ell : ℝ := max b 0 + 1
  have hellpos : 0 < ell := by dsimp [ell]; positivity
  have hb_le : b ≤ ell := by dsimp [ell]; linarith [le_max_left b 0]
  have hc : 0 < 1 / (8 * K * ell) := by positivity
  filter_upwards [hlog.def hc, hT.eventually (eventually_gt_atTop (1 : ℝ))]
    with P hsmall hT1
  let L : ℝ := Real.log (T P)
  have hLpos : 0 < L := by dsimp [L]; exact Real.log_pos hT1
  have hTpos : 0 < T P := by linarith
  have hlog_le : L ≤ ell⁻¹ * (K⁻¹ * 8⁻¹) * T P := by
    simpa [L, Real.norm_eq_abs, abs_of_pos hLpos, abs_of_pos hTpos] using hsmall
  have hden : 0 < 4 * K * L := by positivity
  have hsge : 2 * ell ≤ T P / (4 * K * L) := by
    rw [le_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (by positivity : 0 ≤ 8 * K * ell)
    have hright : 8 * K * ell * (ell⁻¹ * (K⁻¹ * 8⁻¹) * T P) = T P := by
      field_simp [ne_of_gt hK, ne_of_gt hellpos]
    nlinarith [hmul, hright]
  linarith [hb_le, hsge]

lemma tendsto_exp_neg_s_zero_const (K : ℝ) (hK : 0 < K) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun P : ℕ =>
      Real.exp (-(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / c))) atTop (nhds 0) := by
  have hs := tendsto_log_div_log_atTop K hK
  have hmul : Tendsto (fun P : ℕ =>
      Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / c) atTop atTop :=
    hs.atTop_div_const hc
  have hneg : Tendsto (fun P : ℕ =>
      -(Real.log (2 * (P : ℝ)) /
        (4 * K * Real.log (Real.log (2 * (P : ℝ)))) / c)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  exact Real.tendsto_exp_atBot.comp hneg

theorem tendsto_two_mul_pow_mul_X_minus_rpow_zero (K : ℝ) (hK : 0 < K)
    (m : ℕ → ℕ)
    (hm2 : ∀ᶠ P : ℕ in atTop, 2 ≤ m P)
    (hmK : ∀ᶠ P : ℕ in atTop,
      (m P : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ)))) :
    Tendsto (fun P : ℕ => ((2 * (m P : ℝ)) ^ (2 * m P)) *
      (X_minus P (m P) : ℝ) ^ (-(1 / 48 : ℝ))) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_
    (tendsto_exp_neg_s_zero_const K hK 96 (by norm_num))
  · filter_upwards [hm2] with P hmP
    have hbase : 0 < 2 * (m P : ℝ) := by positivity
    have hX : 0 ≤ (X_minus P (m P) : ℝ) := by positivity
    exact mul_nonneg (pow_nonneg hbase.le _) (Real.rpow_nonneg hX _)
  · filter_upwards [eventually_two_mul_pow_mul_X_minus_rpow_le_exp_neg K hK,
      hm2, hmK] with P h hmP hmKP
    exact h (m P) hmP hmKP

theorem tendsto_exp_mul_log_div_X_minus_zero (K C : ℝ) (hK : 0 < K) (hC : 0 ≤ C)
    (m : ℕ → ℕ)
    (hm2 : ∀ᶠ P : ℕ in atTop, 2 ≤ m P)
    (hmK : ∀ᶠ P : ℕ in atTop,
      (m P : ℝ) ≤ K * Real.log (Real.log (2 * (P : ℝ)))) :
    Tendsto (fun P : ℕ =>
      Real.exp (C * (m P : ℝ) * Real.log (m P : ℝ)) /
        (X_minus P (m P) : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_
    (tendsto_exp_neg_s_zero_const K hK 2 (by norm_num))
  · filter_upwards [hm2] with P hmP
    have hexp : 0 ≤ Real.exp (C * (m P : ℝ) * Real.log (m P : ℝ)) :=
      (Real.exp_pos _).le
    have hX : 0 ≤ (X_minus P (m P) : ℝ) := by positivity
    exact div_nonneg hexp hX
  · filter_upwards [eventually_exp_mul_log_div_X_minus_le_exp_neg K C hK hC,
      hm2, hmK] with P h hmP hmKP
    exact h (m P) hmP hmKP

end EllipticCoverage.M4Core
