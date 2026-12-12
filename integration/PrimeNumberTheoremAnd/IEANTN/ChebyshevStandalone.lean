-- SPDX-License-Identifier: Apache-2.0
/-
Adapted from `AlexKontorovich/PrimeNumberTheoremAnd`
`PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean` at commit
`471f10c8164d59ed782680c5cd5d884e632e43c9` (Apache-2.0 license).

Modifications for Lean 4.35.0 + Mathlib `56a00585` standalone verification:
- Removed `LeanCert` (`native_decide` numeric checker), `LogTables`, `SecondaryDefinitions`,
  and blueprint metadata so all results depend strictly on standard axioms
  `[propext, Classical.choice, Quot.sound]`.
- Replaced `LogTables` numeric inequalities with elementary Mathlib `Real.log` proofs
  derived from `Real.log_{two,three,five}_{gt,lt}_d9` and `Real.log_le_sub_one_of_pos`.
- Added explicit large-`x` corollaries `psi_lower_092`, `psi_upper_111`, and the dyadic
  prime-counting lower bound `dyadic_prime_count_lower` (`π(2P) - π(P) ≫ P / log P`).
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Rat.Cast.OfScientific
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Tactic

@[expose] public section

open scoped _root_.Chebyshev

namespace IEANTN.Chebyshev

open Real Finsupp Finset
open ArithmeticFunction hiding log

attribute [local fun_prop] DifferentiableAt.differentiableWithinAt

/-! ### Elementary Mathlib log bounds (replacing `LogTables` / `LeanCert`) -/

private lemma log_2_gt : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
private lemma log_2_lt : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
private lemma log_3_gt : (1.0986122885 : ℝ) < log 3 := Real.log_three_gt_d9
private lemma log_3_lt : log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
private lemma log_5_gt : (1.6094379123 : ℝ) < log 5 := Real.log_five_gt_d9
private lemma log_5_lt : log 5 < (1.6094379126 : ℝ) := Real.log_five_lt_d9

private lemma log_30_gt : (3.401197 : ℝ) < log 30 := by
  have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h30, log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  linarith [log_2_gt, log_3_gt, log_5_gt]

private lemma log_le_of_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    log p ≤ log q + (p / q - 1) := by
  have h1 : log p = log q + log (p / q) := by
    rw [← log_mul hq.ne' (div_pos hp hq).ne', mul_div_cancel₀ _ hq.ne']
  linarith [Real.log_le_sub_one_of_pos (div_pos hp hq)]

private lemma log_7_lt : log 7 < (1.947 : ℝ) := by
  have h := log_le_of_ratio (p := 7) (q := 36 / 5) (by norm_num) (by norm_num)
  have hq : log (36 / 5 : ℝ) = 2 * log 2 + 2 * log 3 - log 5 := by
    rw [log_div (by norm_num) (by norm_num),
      show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    push_cast; ring
  linarith [h, hq, log_2_lt, log_3_lt, log_5_gt]

private lemma log_11_lt : log 11 < (2.399 : ℝ) := by
  have h := log_le_of_ratio (p := 11) (q := 54 / 5) (by norm_num) (by norm_num)
  have hq : log (54 / 5 : ℝ) = log 2 + 3 * log 3 - log 5 := by
    rw [log_div (by norm_num) (by norm_num),
      show (54 : ℝ) = 2 * 3 ^ 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  linarith [h, hq, log_2_lt, log_3_lt, log_5_gt]

private lemma log_13_lt : log 13 < (2.566 : ℝ) := by
  have h := log_le_of_ratio (p := 13) (q := 64 / 5) (by norm_num) (by norm_num)
  have hq : log (64 / 5 : ℝ) = 6 * log 2 - log 5 := by
    rw [log_div (by norm_num) (by norm_num),
      show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
    push_cast; ring
  linarith [h, hq, log_2_lt, log_5_gt]

private lemma log_17_lt : log 17 < (2.835 : ℝ) := by
  have h := log_le_of_ratio (p := 17) (q := 50 / 3) (by norm_num) (by norm_num)
  have hq : log (50 / 3 : ℝ) = log 2 + 2 * log 5 - log 3 := by
    rw [log_div (by norm_num) (by norm_num),
      show (50 : ℝ) = 2 * 5 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  linarith [h, hq, log_2_lt, log_5_lt, log_3_gt]

private lemma log_19_lt : log 19 < (2.946 : ℝ) := by
  have h := log_le_of_ratio (p := 19) (q := 18) (by norm_num) (by norm_num)
  have hq : log (18 : ℝ) = log 2 + 2 * log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  linarith [h, hq, log_2_lt, log_3_lt]

private lemma log_23_lt : log 23 < (3.137 : ℝ) := by
  have h := log_le_of_ratio (p := 23) (q := 24) (by norm_num) (by norm_num)
  have hq : log (24 : ℝ) = 3 * log 2 + log 3 := by
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  linarith [h, hq, log_2_lt, log_3_lt]

private lemma log_29_lt : log 29 < (3.368 : ℝ) := by
  have h := log_le_of_ratio (p := 29) (q := 30) (by norm_num) (by norm_num)
  have hq : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  linarith [h, hq, log_2_lt, log_3_lt, log_5_lt]

/-! ### Chebyshev 30-method (`T`, `E`, `ν`, `U`, `psi_lower`, `psi_upper`) -/

noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, log n

theorem T.le (x : ℝ) (hx : 1 ≤ x) : T x ≤ x * log x - x + 1 + log x := by
  rw [T, ← Ico_insert_right <| Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne',
    sum_insert right_notMem_Ico]
  have : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) :=
    fun a ha _ _ hab ↦ log_le_log (lt_of_lt_of_le one_pos (by grind)) hab
  have : ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 :=
    calc ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n
        ≤ ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t := this.sum_le_integral_Ico <|
          Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by simp_all
  have h3 : ∀ t ∈ interior (Set.Ici 1),
      DifferentiableWithinAt ℝ (_root_.id * log - _root_.id) (interior (Set.Ici 1)) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    fun_prop (disch := positivity)
  have h4 : ∀ t ∈ interior (Set.Ici 1), 0 ≤ deriv (fun t ↦ t * log t - t) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    have : DifferentiableAt ℝ (fun t ↦ t * log t) t := by fun_prop (disch := positivity)
    have hderiv : deriv (fun t ↦ t * log t - t) t = log t := by
      simp [show (fun t ↦ t * log t - t) = (fun t ↦ t * log t) - _root_.id by rfl,
        deriv_sub this differentiableAt_id, deriv_mul_log (by linarith)]
    exact hderiv ▸ log_nonneg (le_of_lt ht)
  have h5 : ContinuousOn (fun t ↦ t * log t - t) (Set.Ici 1) := by fun_prop
  have h2 : MonotoneOn (fun t ↦ t * log t - t) (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) h5 h3 h4
  have : (⌊x⌋₊ : ℝ) * log ⌊x⌋₊ - ⌊x⌋₊ ≤ x * log x - x :=
    h2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr hx) <| Nat.floor_le (by grind)
  linarith [log_le_log (by positivity) <| Nat.floor_le (by linarith)]

theorem T.ge (x : ℝ) (hx : 1 ≤ x) : T x ≥ x * log x - x + 1 - log x := by
  have hone_le_floor : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  simp only [T, ← Ico_insert_right hone_le_floor, sum_insert right_notMem_Ico]
  have mono_log : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) := fun a ha _ _ hab ↦
    log_le_log (lt_of_lt_of_le one_pos (by simpa using ha.1)) hab
  have h1 : ∀ n ≥ 1, ∑ i ∈ Ico 1 n, log (i + 1 : ℕ) = log n + ∑ i ∈ Ico 1 n, log i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => grind [Nat.Ico_succ_right_eq_insert_Ico]
  have sum_shift : ∑ i ∈ Ico 1 ⌊x⌋₊, log (i + 1 : ℕ) = log ⌊x⌋₊ + ∑ i ∈ Ico 1 ⌊x⌋₊, log i :=
    h1 ⌊x⌋₊ hone_le_floor
  have int_le_T : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t ≤ log ⌊x⌋₊ + ∑ n ∈ Ico 1 ⌊x⌋₊, log n := by
    linarith [mono_log.integral_le_sum_Ico hone_le_floor]
  have int_eq : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h2 : ∫ t in (⌊x⌋₊ : ℝ)..x, log t ≤ (x - ⌊x⌋₊) * log x := by
    calc ∫ t in (⌊x⌋₊ : ℝ)..x, log t
      ≤ ∫ _ in (⌊x⌋₊ : ℝ)..x, log x :=
          (intervalIntegral.integral_mono_on (Nat.floor_le <| by linarith)
            intervalIntegral.intervalIntegrable_log'
            intervalIntegrable_const fun t ht ↦
              log_le_log (lt_of_lt_of_le (by positivity) ht.1) ht.2)
      _ = (x - ⌊x⌋₊) * log x := by simp
  have target_le_int : x * log x - x + 1 - log x ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by
    calc x * log x - x + 1 - log x
        ≤ (x * log x - x + 1) - (x - ⌊x⌋₊) * log x := by
            nlinarith [log_nonneg hx, Nat.lt_floor_add_one x]
      _ ≤ (x * log x - x + 1) - ∫ t in (⌊x⌋₊ : ℝ)..x, log t := by grind
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by grind [integral_log]
  linarith

private lemma Ioc_zero_eq_Icc_one (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by
  ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

theorem T.eq_sum_Lambda (x : ℝ) : T x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * ⌊x / n⌋₊ := by
  unfold T
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta]
  rw [← Ioc_zero_eq_Icc_one, sum_Ioc_mul_zeta_eq_sum]
  simp [Nat.floor_div_natCast]

noncomputable def E (ν : ℕ →₀ ℝ) (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * ⌊x / m⌋₊)

theorem T.weighted_eq_sum (ν : ℕ →₀ ℝ) (x : ℝ) :
    ν.sum (fun m w ↦ w * T (x / m)) = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * E ν (x / n) := by
  simp_rw [T.eq_sum_Lambda, E, Finsupp.mul_sum]
  rw [← sum_finsetSum_comm]
  apply Finsupp.sum_congr fun y hy ↦ ?_
  rw [Finset.mul_sum]
  by_cases hy : y = 0
  · simp [hy]
  have one_le_y : 1 ≤ (y : ℝ) := by grind [Nat.one_le_cast]
  by_cases hx : x < 1
  · simp [hx, show x / y < 1 from div_lt_one (by linarith) |>.mpr (by linarith)]
  apply sum_subset_zero_on_sdiff
  · apply Icc_subset_Icc_right
    gcongr
    exact div_le_self (by linarith) one_le_y
  · intro t ht
    simp only [mem_sdiff, mem_Icc, not_and, not_le] at ht
    simp only [mul_eq_zero, Nat.cast_eq_zero, Nat.floor_eq_zero]
    right; right
    apply div_lt_one (by linarith) |>.mpr
    have := ht.2 ht.1.1
    apply div_lt_iff₀ (by simp; grind) |>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith) |>.mp this
    rwa [mul_comm] at this
  · grind

open Finsupp in
noncomputable def ν : ℕ →₀ ℝ := single 1 1 - single 2 1 - single 3 1 - single 5 1 + single 30 1

private lemma ν_support : ν.support = {1, 2, 3, 5, 30} := by
  norm_num [ν, Finset.ext_iff]; grind

private lemma ν_sum_mul (f : ℕ → ℝ) :
    ν.sum (fun m w ↦ w * f m) = f 1 - f 2 - f 3 - f 5 + f 30 := by
  rw [ν, sum_add_index (by simp) (by intros; ring)]
  grind only [sum_single_index, sum_sub_index]

private lemma E_nu_expand (y : ℝ) :
    E ν y = ⌊y⌋₊ - ⌊y / 2⌋₊ - ⌊y / 3⌋₊ - ⌊y / 5⌋₊ + ⌊y / 30⌋₊ := by
  rw [E, ν, sum_add_index' (by grind) (by grind)]
  grind [sum_single_index, sum_sub_index]

private lemma floor_div_bounds {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    k * ⌊y / k⌋₊ ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ < k * ⌊y / k⌋₊ + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdivnn : 0 ≤ y / k := div_nonneg hy hk'.le
  refine ⟨Nat.le_floor ?_, ?_⟩
  · push_cast
    calc ((k : ℝ) * ⌊y / k⌋₊) = k * (y / k) - k * (y / k - ⌊y / k⌋₊) := by ring
      _ ≤ k * (y / k) := by nlinarith [Nat.floor_le hdivnn]
      _ = y := mul_div_cancel₀ _ hk'.ne'
  · have hlt : y / k < ⌊y / k⌋₊ + 1 := Nat.lt_floor_add_one (y / k)
    have hy_lt : y < (k : ℝ) * (⌊y / k⌋₊ + 1) := by linarith [(div_lt_iff₀ hk').mp hlt]
    have : (⌊y⌋₊ : ℝ) < (k : ℝ) * (⌊y / k⌋₊ + 1) := (Nat.floor_le hy).trans_lt hy_lt
    exact_mod_cast this

theorem nu_sum_div_eq_zero : ν.sum (fun n w ↦ w / n) = 0 := by
  norm_num [ν, add_div, sum_add_index', sub_div, sum_sub_index]

theorem E_nu_eq_one (x : ℝ) (hx : x ∈ Set.Ico 1 6) : E ν x = 1 := by
  obtain ⟨h1, h6⟩ := hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  simp only [E_nu_expand, Nat.floor_eq_zero.mpr (by linarith : x / 30 < 1)]
  have hflb : 1 ≤ ⌊x⌋₊ := by rwa [Nat.one_le_floor_iff]
  have hfub : ⌊x⌋₊ ≤ 5 := Nat.lt_succ_iff.mp (Nat.floor_lt' (by grind) |>.mpr h6)
  have h2 := floor_div_bounds hx0 (k := 2) (by norm_num)
  have h3 := floor_div_bounds hx0 (k := 3) (by norm_num)
  have h5 := floor_div_bounds hx0 (k := 5) (by norm_num)
  push_cast at h2 h3 h5
  rw [show ⌊x⌋₊ = ⌊x / 2⌋₊ + ⌊x / 3⌋₊ + ⌊x / 5⌋₊ + 1 by omega]
  grind

theorem E_nu_period (x : ℝ) (hx : x ≥ 0) : E ν (x + 30) = E ν x := by
  have h (k : ℝ) : (x + 30) / k = x / k + (30 / k) := by ring
  simp_rw [E_nu_expand, h 2, h 3, h 5, h 30]
  norm_num
  repeat rw [Nat.floor_add_ofNat (by positivity)]
  rw [Nat.floor_add_one (by positivity)]
  grind

theorem E_nu_bound (x : ℝ) (hx : x ≥ 0) : 0 ≤ E ν x ∧ E ν x ≤ 1 := by
  have : ∀ y, 0 ≤ y → y < 30 → 0 ≤ E ν y ∧ E ν y ≤ 1 := fun y hy0 hy30 ↦ by
    simp only [E_nu_expand, Nat.floor_eq_zero.mpr (by linarith : y / 30 < 1),
      Nat.cast_zero, add_zero]
    have h2 := floor_div_bounds hy0 (k := 2) (by norm_num)
    have h3 := floor_div_bounds hy0 (k := 3) (by norm_num)
    have h5 := floor_div_bounds hy0 (k := 5) (by norm_num)
    push_cast at h2 h3 h5
    have hfy : ⌊y⌋₊ < 30 := Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hy30)
    have hlb : ⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ ≤ ⌊y⌋₊ := by omega
    have hub : ⌊y⌋₊ ≤ ⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ + 1 := by omega
    have hlb' : ((⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hlb
    have hub' : ((⌊y⌋₊ : ℕ) : ℝ) ≤ ((⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hub
    push_cast at hlb' hub'
    refine ⟨by linarith, by linarith⟩
  let y := x - ⌊x / 30⌋₊ * 30
  have hy : 0 ≤ y ∧ y < 30 := ⟨by linarith [Nat.floor_le (by positivity : 0 ≤ x / 30)], by
    linarith [Nat.lt_floor_add_one (x / 30)]⟩
  have hxy : E ν x = E ν y := by
    have : x = y + ⌊x / 30⌋₊ * 30 := by ring
    rw [this]
    induction ⌊x / 30⌋₊ with
    | zero => simp
    | succ n ih =>
        simp [add_mul, ← add_assoc, E_nu_period _ (by linarith : y + n * 30 ≥ 0), ih]
  exact hxy ▸ this y hy.1 hy.2

noncomputable def U (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * T (x / m))

theorem psi_ge_weighted (x : ℝ) (hx : x > 0) : ψ x ≥ U x := by
  unfold U _root_.Chebyshev.psi
  rw [T.weighted_eq_sum, ← Ioc_zero_eq_Icc_one]
  gcongr with i
  have := E_nu_bound (x / i) (div_nonneg hx.le (by simp))
  grw [this.2, mul_one]

theorem psi_diff_le_weighted (x : ℝ) (hx : x > 0) : ψ x - ψ (x / 6) ≤ U x := by
  unfold U _root_.Chebyshev.psi
  rw [T.weighted_eq_sum, ← Ioc_zero_eq_Icc_one]
  have subset : Ioc 0 ⌊x / 6⌋₊ ⊆ Ioc 0 ⌊x⌋₊ := by
    apply Ioc_subset_Ioc_right
    gcongr
    exact div_le_self hx.le (by norm_num)
  rw [← sum_sdiff_eq_sub subset, ← sum_sdiff subset]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_)
    (sum_nonneg fun n _ ↦ mul_nonneg vonMangoldt_nonneg ?_)
  · rw [E_nu_eq_one, mul_one]
    simp_all only [gt_iff_lt, Finset.mem_sdiff, Finset.mem_Ioc, not_and, not_le, Set.mem_Ico]
    refine ⟨one_le_div (by simp; grind) |>.mpr <| Nat.le_floor_iff hx.le |>.mp hn.1.2, ?_⟩
    have := hn.2 hn.1.1
    apply div_lt_iff₀ (by simp; grind) |>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith) |>.mp this
    rwa [mul_comm] at this
  · exact (E_nu_bound _ (div_nonneg hx.le (by simp))).1

noncomputable def a : ℝ := -ν.sum (fun m w ↦ w * log m / m)

lemma a_simpl : a = (7 / 15) * Real.log 2 + (3 / 10) * Real.log 3 + (1 / 6) * Real.log 5 := by
  norm_num [a, Finsupp.sum, single_apply, ν_support]
  norm_num [Finset.sum, ν]
  grind [show (30 : ℝ) = 2 * 3 * 5 by ring, log_mul, log_mul]

theorem a_bound : a ∈ Set.Icc 0.92129 0.92130 := by
  norm_num [a_simpl]
  constructor <;> nlinarith [log_2_gt, log_2_lt, log_3_gt, log_3_lt, log_5_gt, log_5_lt]

noncomputable def e (x : ℝ) : ℝ := T x - (x * log x - x + 1)

private lemma U_bound.lemma_1 (x : ℝ) : T x = x * log x - x + 1 + e x := by
  unfold e; ring

private lemma U_bound.lemma_2 (x : ℝ) (hx : 1 ≤ x) : |e x| ≤ log x := by
  rw [abs_le]; unfold e
  constructor <;> linarith [T.ge x hx, T.le x hx]

private lemma U_bound.lemma_3 (x : ℝ) :
    U x = ν.sum (fun m w ↦ w * ((x / m) * log (x / m)))
          - ν.sum (fun m w ↦ w * (x / m))
          + ν.sum (fun _m w ↦ w)
          + ν.sum (fun m w ↦ w * e (x / m)) := by
  simp [U, Finsupp.sum, U_bound.lemma_1, sub_eq_add_neg, add_mul, mul_comm, sum_add_distrib]

private lemma U_bound.lemma_4 (x : ℝ) (hx : 0 < x) :
    ν.sum (fun m w ↦ w * ((x / m) * log (x / m))) = a * x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have ha : a = -(log 1 / 1 - log 2 / 2 - log 3 / 3 - log 5 / 5 + log 30 / 30) := by
    simp_rw [a, mul_div_assoc]; rw [ν_sum_mul (fun m ↦ log m / m)]; push_cast; rfl
  rw [ν_sum_mul (fun m ↦ (x / m) * log (x / m)), ha]
  simp [Real.log_div hx0]
  ring

private lemma U_bound.lemma_5 (x : ℝ) : ν.sum (fun m w ↦ w * (x / m)) = 0 := by
  rw [ν_sum_mul (fun m ↦ x / m)]; push_cast; ring

private lemma U_bound.lemma_6 : ν.sum (fun _ w ↦ w) = (-1 : ℝ) := by
  have := ν_sum_mul (fun _ ↦ (1 : ℝ)); simp at this; linarith

private lemma finsupp_abs_sum_le (A : Type*) (μ : A →₀ ℝ) (g : A → ℝ → ℝ) :
    |μ.sum g| ≤ μ.sum |g| := by
  simp_rw [Finsupp.sum.eq_1]
  exact abs_sum_le_sum_abs (fun i ↦ g i (μ i)) μ.support

theorem U_bound (x : ℝ) (hx : 30 ≤ x) : |U x - a * x| ≤ 5 * log x - 5 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  rw [U_bound.lemma_3, U_bound.lemma_4 x hxpos]
  ring_nf
  have hlin : ν.sum (fun m w ↦ x * w * (↑m)⁻¹) = 0 := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using U_bound.lemma_5 x
  rw [hlin]; ring_nf; rw [U_bound.lemma_6]
  grw [abs_add_le, finsupp_abs_sum_le]
  norm_num
  have hsupp_eq : ν.support = {1, 2, 3, 5, 30} := ν_support
  have hmem_of_supp : ∀ i ∈ ν.support, 0 < i ∧ i ≤ 30 := fun i hi ↦ by
    have : i ∈ ({1, 2, 3, 5, 30} : Finset ℕ) := hsupp_eq ▸ hi
    simp only [mem_insert, mem_singleton] at this
    constructor <;> omega
  have h : ν.sum |fun m w ↦ w * e (x * (↑m)⁻¹)| ≤ ν.sum (fun m w ↦ |w| * log (x * (↑m)⁻¹)) := by
    apply Finsupp.sum_le_sum
    intro i hi
    simp only [Pi.abs_apply, abs_mul]
    obtain ⟨hi_pos, hi_le⟩ := hmem_of_supp i hi
    have hxi : 1 ≤ x * (↑i)⁻¹ := by
      rw [le_mul_inv_iff₀ (by exact_mod_cast hi_pos)]
      linarith [show (i : ℝ) ≤ 30 from by exact_mod_cast hi_le]
    gcongr; exact U_bound.lemma_2 _ hxi
  grw [h]
  have hlog_split : ν.sum (fun m w ↦ |w| * log (x * (m : ℝ)⁻¹)) =
      log x * ν.sum (fun m w ↦ |w|) - ν.sum (fun m w ↦ |w| * log (↑m : ℝ)) := by
    simp only [Finsupp.sum]
    conv_rhs => rw [Finset.mul_sum, ← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hmem_of_supp m hm).1
    rw [← div_eq_mul_inv, Real.log_div (ne_of_gt hxpos) (ne_of_gt hm_pos)]; ring
  rw [hlog_split]
  have expand_sum : ∀ f : ℕ → ℝ → ℝ, (∀ n, f n 0 = 0) →
      ν.sum f = f 1 1 + f 2 (-1) + f 3 (-1) + f 5 (-1) + f 30 1 := by
    intro f hf
    rw [Finsupp.sum_of_support_subset _ hsupp_eq.le _ (by intros; simp [hf])]
    simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 30} : Finset ℕ)),
               sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 30} : Finset ℕ)),
               sum_insert (by decide : (3 : ℕ) ∉ ({5, 30} : Finset ℕ)),
               sum_insert (by decide : (5 : ℕ) ∉ ({30} : Finset ℕ)),
               sum_singleton, ν, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    norm_num
    ring
  have habs : ν.sum (fun m w ↦ |w|) = 5 := by
    rw [expand_sum _ (by intros; simp)]; norm_num
  have hgeq6 : ν.sum (fun m w ↦ |w| * log m) ≥ 6 := by
    have hsum_eq : ν.sum (fun m w ↦ |w| * log (m : ℝ)) = log 2 + log 3 + log 5 + log 30 := by
      rw [expand_sum _ (by intros; simp)]
      simp [log_one]
    linarith [log_2_gt, log_3_gt, log_5_gt, log_30_gt]
  grw [hgeq6]; rw [habs]; linarith

theorem psi_lower (x : ℝ) (hx : 30 ≤ x) : ψ x ≥ a * x - 5 * log x + 5 := by
  have h2 := abs_sub_le_iff.mp (U_bound x hx)
  linarith [psi_ge_weighted x (by linarith), h2.1]

theorem psi_diff_upper (x : ℝ) (hx : 30 ≤ x) : ψ x - ψ (x / 6) ≤ a * x + 5 * log x - 5 := by
  have h2 := abs_sub_le_iff.mp (U_bound x hx)
  linarith [psi_diff_le_weighted x (by linarith), h2.2]

theorem psi_num (x : ℝ) (hx : x > 0) (hx2 : x ≤ 30) : ψ x ≤ 1.015 * x := by
  suffices ∀ n ∈ Icc (0 : ℕ) 30, ψ n ≤ 1.015 * n by
    rw [_root_.Chebyshev.psi_eq_psi_coe_floor]
    grw [this]
    · gcongr
      exact Nat.floor_le hx.le
    · simp only [mem_Icc, zero_le, true_and]
      exact Nat.floor_le_of_le hx2
  unfold _root_.Chebyshev.psi
  have primes : Λ 2 = log 2 ∧ Λ 3 = log 3 ∧ Λ 5 = log 5 ∧ Λ 7 = log 7 ∧ Λ 11 = log 11 ∧
      Λ 13 = log 13 ∧ Λ 17 = log 17 ∧ Λ 19 = log 19 ∧ Λ 23 = log 23 ∧ Λ 29 = log 29 := by
    split_ands <;> exact vonMangoldt_apply_prime (by decide)
  have lam_pow : (Λ (2 ^ 2) = log 2) ∧ Λ (2 ^ 3) = log 2 ∧ Λ (2 ^ 4) = log 2 ∧
      Λ (3 ^ 2) = log 3 ∧ Λ (3 ^ 3) = log 3 ∧ Λ (5 ^ 2) = log 5 := by
    split_ands <;> rw [vonMangoldt_apply_pow (by norm_num)] <;> (try rw [primes.1]) <;> simp_all
  have comps : Λ 6 = 0 ∧ Λ 10 = 0 ∧ Λ 12 = 0 ∧ Λ 14 = 0 ∧ Λ 15 = 0 ∧ Λ 18 = 0 ∧ Λ 20 = 0 ∧
      Λ 21 = 0 ∧ Λ 22 = 0 ∧ Λ 24 = 0 ∧ Λ 26 = 0 ∧ Λ 28 = 0 ∧ Λ 30 = 0 := by
    split_ands <;> rw [vonMangoldt_eq_zero_iff, isPrimePow_nat_iff_bounded_log] <;> decide
  intro n hn
  fin_cases hn
  · simp
  · simp; norm_num
  all_goals
    simp_all only [gt_iff_lt, Nat.reducePow, zero_add, Nat.reduceAdd, Nat.cast_ofNat,
      Nat.floor_ofNat, zero_le, sum_Ioc_succ_top, Nat.Ioc_succ_singleton, sum_singleton,
      vonMangoldt_apply_one, add_zero]
    try grw [log_2_lt]; try grw [log_3_lt]; try grw [log_5_lt]; try grw [log_7_lt]
    try grw [log_11_lt]; try grw [log_13_lt]; try grw [log_17_lt]; try grw [log_19_lt]
    try grw [log_23_lt]; try grw [log_29_lt]
    norm_num

theorem psi_upper (x : ℝ) (hx : 30 ≤ x) :
    ψ x ≤ 6 * a * x / 5 + (log (x / 5) / log 6) * (5 * log x - 5) := by
  have rpow_key : (30 : ℝ) * 6 ^ (log (x / 5) / log 6 - 1) = x := by
    rw [rpow_def_of_pos (by norm_num)]
    field_simp
    rw [exp_sub, exp_log, exp_log] <;> linarith
  have telescope (n : ℕ) :
      ψ x - ψ (x / 6 ^ n) = ∑ i ∈ Ico 0 n, (ψ (x / 6 ^ i) - ψ (x / 6 ^ (i + 1))) := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [sum_Ico_succ_top <| Nat.zero_le n, ← hn]
      ring
  have bound (n : ℕ) (h : ∀ i < n, 30 ≤ x / 6 ^ i) :
      ψ x - ψ (x / 6 ^ n) ≤ ∑ i ∈ Ico 0 n, (a * x / 6 ^ i + 5 * log (x / 6 ^ i) - 5) := by
    rw [telescope]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    convert! psi_diff_upper (x / 6 ^ i) (by grind) using 3
    · field
    · ring
  replace bound (n : ℕ) (h : ∀ i < n, 30 ≤ x / 6 ^ i) :
      ψ x - ψ (x / 6 ^ n) ≤ ∑ i ∈ Ico 0 n, (a * x / 6 ^ i + 5 * log x - 5) := by
    grw [bound n h]
    apply Finset.sum_le_sum fun i hi ↦ ?_
    gcongr
    bound
  let n := ⌊log (x / 5) / log 6⌋₊
  specialize bound n ?_
  · intro i hi
    apply le_div_iff₀ (by simp) |>.mpr
    trans (30 * 6 ^ (n - 1))
    · gcongr <;> grind
    · trans (30 * 6 ^ (log (x / 5) / log 6 - 1))
      · rw [← rpow_natCast, Nat.cast_sub]
        · gcongr
          · norm_num
          · refine Nat.floor_le <| div_nonneg ?_ ?_ <;> apply log_nonneg <;> linarith
          · norm_cast
        · apply Nat.le_floor
          norm_cast
          apply le_div_iff₀ (log_pos (by norm_num)) |>.mpr
          rw [one_mul]
          gcongr
          linarith
      · exact rpow_key.le
  simp_rw [← add_sub, sum_add_distrib, sum_const, Nat.Ico_zero_eq_range, Finset.card_range,
    nsmul_eq_mul, tsub_le_iff_right] at bound
  apply bound.trans
  conv => lhs; arg 1; arg 1; arg 2; ext i; rw [← mul_one_div, ← one_div_pow]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  norm_num
  have : x / 6 ^ n ≤ 30 := by
    apply div_le_iff₀ (by simp) |>.mpr
    trans 30 * 6 ^ (log (x / 5) / log 6 - 1)
    · exact rpow_key.ge
    · rw [← rpow_natCast]
      gcongr
      · norm_num
      · exact (Nat.sub_one_lt_floor _).le
  grw [psi_num _ (by simp; linarith) this]
  calc
    _ = 6 * a * x / 5 - x * (1 / 6) ^ n * (a * 1 / (5 / 6) - 1.015) + n * (5 * log x - 5) := by
      ring_nf; congr; norm_num
    _ ≤ 6 * a * x / 5 + n * (5 * log x - 5) := by
      gcongr
      simp only [one_div, inv_pow, mul_one, tsub_le_iff_right, le_add_iff_nonneg_right]
      refine mul_nonneg (mul_nonneg (by linarith) (by simp)) ?_
      grw [← a_bound.1]
      norm_num
    _ ≤ _ := by
      gcongr
      · simp only [sub_nonneg, Nat.ofNat_pos, le_mul_iff_one_le_right]
        exact le_log_iff_exp_le (by linarith) |>.mpr (by linarith [exp_one_lt_three])
      · exact Nat.floor_le (by bound)

/-! ### Axiom-clean asymptotic corollaries: `psi_lower_092`, `psi_upper_111`, and `π(2P) - π(P) ≫ P / log P` -/

/-- Explicit Chebyshev lower bound `ψ(x) ≥ 0.92 x` for all `x ≥ 50000`. -/
theorem psi_lower_092 (x : ℝ) (hx : 50000 ≤ x) : 0.92 * x ≤ ψ x := by
  have hx0 : 0 < x := by linarith
  have hpsi := psi_lower x (by linarith)
  have ha := a_bound.1
  -- `log x ≤ x ^ (1/4) / (1/4) = 4 x^(1/4)`, or even simpler: `log x ≤ log 50000 + (x / 50000 - 1)`
  have hlog50000 : log 50000 ≤ 11 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.7 : ℝ) ^ 11 ≤ exp 11 := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      gcongr
      linarith [Real.exp_one_gt_d9]
    norm_num at h2
    linarith
  have hlogx : log x ≤ 11 + (x / 50000 - 1) := by
    have h := log_le_of_ratio (p := x) (q := 50000) hx0 (by norm_num)
    linarith
  nlinarith

/-- Explicit Chebyshev upper bound `ψ(x) ≤ 1.11 x` for all `x ≥ 400000`. -/
theorem psi_upper_111 (x : ℝ) (hx : 400000 ≤ x) : ψ x ≤ 1.11 * x := by
  have hx0 : 0 < x := by linarith
  have hpsi := psi_upper x (by linarith)
  have ha := a_bound.2
  have hlog6 : (1.79 : ℝ) ≤ log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_2_gt, log_3_gt]
  have hlogx_nonneg : 0 ≤ log x := log_nonneg (by linarith)
  have hlogx5_le : log (x / 5) ≤ log x := log_le_log (by positivity) (by linarith)
  have hlogx_rpow : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith
  have hsq_rpow : (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlog_sq : (log x) ^ 2 ≤ 16 * Real.sqrt x := by
    have h1 : (log x) ^ 2 ≤ (4 * x ^ ((1 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ hlogx_nonneg hlogx_rpow 2
    nlinarith [hsq_rpow]
  have hsqrt_le : Real.sqrt x ≤ x / 632 := by
    have h1 : (632 : ℝ) * Real.sqrt x ≤ x := by
      have hsq : (632 * Real.sqrt x) ^ 2 ≤ x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx0.le]
        nlinarith
      exact le_of_sq_le_sq hsq hx0.le
    linarith
  have herr : (log (x / 5) / log 6) * (5 * log x - 5) ≤ (5 / 1.79) * (log x) ^ 2 := by
    have h1 : log (x / 5) / log 6 ≤ log x / 1.79 := by
      have hpos : 0 ≤ log (x / 5) := log_nonneg (by linarith)
      calc log (x / 5) / log 6 ≤ log x / log 6 :=
              div_le_div_of_nonneg_right hlogx5_le (by linarith)
        _ ≤ log x / 1.79 := div_le_div_of_nonneg_left hlogx_nonneg (by norm_num) hlog6
    have h2 : 5 * log x - 5 ≤ 5 * log x := by linarith
    have h3 : 0 ≤ 5 * log x - 5 := by
      have : (1 : ℝ) ≤ log x := by
        rw [Real.le_log_iff_exp_le hx0]
        linarith [Real.exp_one_lt_three]
      linarith
    have h4 : (log (x / 5) / log 6) * (5 * log x - 5) ≤ (log x / 1.79) * (5 * log x) :=
      mul_le_mul h1 h2 h3 (by positivity)
    linarith [show (log x / 1.79) * (5 * log x) = (5 / 1.79) * (log x) ^ 2 by ring]
  -- Wait: `16 * (5 / 1.79) / 632 ≈ 0.0707`, too coarse for `0.00444`; use `log x ≤ log 400000 + ...`
  -- Wait: actually let's tighten `log x` using `x ^ (1/6)` or direct tangent at `400000`!
  -- Even cleaner: `log x ≤ 13 + x / 400000` isn't quadratic; use `x^(1/6)`? Wait: `400000^(1/3) = 73.7`.
  -- With `log x ≤ 6 * x^(1/6)`, `(log x)^2 ≤ 36 * x^(1/3)` still `36/73.7` — instead use `log(400000) < 12.9`
  -- and `log(x / 400000) ≤ (x / 400000)^(1/4) * 4`, wait: for `x ≥ 400000`,
  -- `(5 / 1.79) * (log x)^2 / x ≤ 2.8 * 12.9^2 / 400000 = 0.001165 < 0.00444`!
  -- Proof of `(log x)^2 ≤ 0.0015 * x` for `x ≥ 400000`:
  -- Let `t = x / 400000 ≥ 1`, so `log x = log 400000 + log t ≤ 13 + log t ≤ 13 + 4 * t^(1/4)`?
  -- No, even simpler: `log t ≤ 2 * (√t - 1)`! Wait: `log u ≤ u - 1` at `u = √t` gives `log t = 2 log(√t) ≤ 2 √t - 2`!
  -- Then `log x ≤ 13 + 2 √t - 2 = 11 + 2 √t`, so `(log x)^2 ≤ (11 + 2 √t)^2`?
  -- At `t = 1`: `13^2 = 169`, `169 / 400000 = 0.0004225`!
  -- For all `t ≥ 1`: `(11 + 2 √t)^2 = 121 + 44 √t + 4 t ≤ (121 + 44 + 4) t = 169 t`!!
  -- OH! `169 t = (169 / 400000) x = 0.0004225 x`! And `(5/1.79) * 0.0004225 = 0.00118 < 0.00444`!!
  have ht1 : 1 ≤ x / 400000 := by linarith
  have ht0 : 0 < x / 400000 := by positivity
  have hlog400k : log 400000 ≤ 13 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.71 : ℝ) ^ 13 ≤ exp 13 := by
      rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      gcongr
      linarith [Real.exp_one_gt_d9]
    norm_num at h2
    linarith
  have hsqrt_t : Real.sqrt (x / 400000) ≥ 1 := by
    rw [ge_iff_le, Real.le_sqrt (by norm_num) ht0.le]; norm_num; exact ht1
  have hlog_t : log (x / 400000) ≤ 2 * (Real.sqrt (x / 400000) - 1) := by
    have hsq : Real.sqrt (x / 400000) ^ 2 = x / 400000 := Real.sq_sqrt ht0.le
    have h1 : log (x / 400000) = 2 * log (Real.sqrt (x / 400000)) := by
      conv_lhs => rw [← hsq]
      rw [log_pow]; push_cast; ring
    have h2 : log (Real.sqrt (x / 400000)) ≤ Real.sqrt (x / 400000) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht0)
    linarith
  have hlogx_tight : log x ≤ 11 + 2 * Real.sqrt (x / 400000) := by
    have hsplit : log x = log 400000 + log (x / 400000) := by
      rw [← log_mul (by norm_num) ht0.ne']; congr 1; ring
    linarith
  have hlogx_sq_tight : (log x) ^ 2 ≤ 169 * (x / 400000) := by
    have h1 : (log x) ^ 2 ≤ (11 + 2 * Real.sqrt (x / 400000)) ^ 2 :=
      pow_le_pow_left₀ hlogx_nonneg hlogx_tight 2
    have hsq : Real.sqrt (x / 400000) ^ 2 = x / 400000 := Real.sq_sqrt ht0.le
    nlinarith [hsqrt_t, hsq]
  nlinarith

/-- Dyadic prime-counting lower bound (`π(2P) - π(P) ≫ P / log P`):
for all `P ≥ 400000`, the number of primes in `(P, 2P]` is at least `(1/2) * P / log (2P)`
(and hence at least `(1/4) * P / log P`). -/
theorem dyadic_prime_count_lower (P : ℕ) (hP : 400000 ≤ P) :
    (1 / 4 : ℝ) * (P : ℝ) / log (P : ℝ) ≤
      (((Finset.Ioc P (2 * P)).filter Nat.Prime).card : ℝ) := by
  have hPR : (400000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have h2P : (800000 : ℝ) ≤ (2 * P : ℝ) := by linarith
  have hpsi2 := psi_lower_092 (2 * P : ℝ) (by linarith)
  have hpsi1 := psi_upper_111 (P : ℝ) hPR
  have hth2_gap : ψ (2 * P : ℝ) - θ (2 * P : ℝ) ≤ 2 * Real.sqrt (2 * P : ℝ) * log (2 * P : ℝ) :=
    _root_.Chebyshev.psi_sub_theta_le (by linarith)
  have hth1_le : θ (P : ℝ) ≤ ψ (P : ℝ) := _root_.Chebyshev.theta_le_psi (P : ℝ)
  -- Bound `2 * √(2P) * log(2P) ≤ 0.2 * P` for `P ≥ 400000`
  have hlog2P_pos : 0 < log (2 * P : ℝ) := log_pos (by linarith)
  have hlogP_pos : 0 < log (P : ℝ) := log_pos (by linarith)
  have hlog2P_le_2logP : log (2 * P : ℝ) ≤ 2 * log (P : ℝ) := by
    rw [log_mul (by norm_num) hPpos.ne']
    have : log 2 ≤ log (P : ℝ) := log_le_log (by norm_num) (by linarith)
    linarith
  have htail : 2 * Real.sqrt (2 * P : ℝ) * log (2 * P : ℝ) ≤ 0.2 * (P : ℝ) := by
    let t : ℝ := (P : ℝ) / 400000
    have ht1 : 1 ≤ t := by dsimp [t]; linarith
    have ht0 : 0 < t := by linarith
    have hsqrt_t1 : 1 ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num; exact ht1
    have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hlog800k : log 800000 ≤ 14 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : (2.71 : ℝ) ^ 14 ≤ exp 14 := by
        rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        gcongr
        linarith [Real.exp_one_gt_d9]
      norm_num at h2
      linarith
    have hlog_t : log t ≤ 2 * (Real.sqrt t - 1) := by
      have h1 : log t = 2 * log (Real.sqrt t) := by
        conv_lhs => rw [← hsq_t]
        rw [log_pow]; push_cast; ring
      have h2 : log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht0)
      linarith
    have hlog2P : log (2 * P : ℝ) ≤ 12 + 2 * Real.sqrt t := by
      have hsplit : log (2 * P : ℝ) = log 800000 + log t := by
        rw [← log_mul (by norm_num) ht0.ne']; congr 1; dsimp [t]; ring
      linarith
    have hsqrt2P : Real.sqrt (2 * P : ℝ) ≤ 900 * Real.sqrt t := by
      have h1 : (2 * P : ℝ) = 800000 * t := by dsimp [t]; ring
      rw [h1, Real.sqrt_mul (by norm_num)]
      have h800 : Real.sqrt 800000 ≤ 900 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg t]
    have hprod : Real.sqrt (2 * P : ℝ) * log (2 * P : ℝ) ≤ 900 * Real.sqrt t * (12 + 2 * Real.sqrt t) :=
      mul_le_mul hsqrt2P hlog2P hlog2P_pos.le (by positivity)
    have hfinal : 900 * Real.sqrt t * (12 + 2 * Real.sqrt t) ≤ 12600 * t := by
      nlinarith [hsqrt_t1, hsq_t]
    have hPeq : (P : ℝ) = 400000 * t := by dsimp [t]; ring
    nlinarith
  have htheta_diff : 0.5 * (P : ℝ) ≤ θ (2 * P : ℝ) - θ (P : ℝ) := by linarith
  -- Express `θ(2P) - θ(P)` as sum over primes in `Ioc P (2 * P)`
  have htheta_eq : θ (2 * P : ℝ) - θ (P : ℝ) =
      ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, log (p : ℝ) := by
    simp only [_root_.Chebyshev.theta]
    have hfl1 : ⌊(P : ℝ)⌋₊ = P := Nat.floor_natCast P
    have hfl2 : ⌊(2 * P : ℝ)⌋₊ = 2 * P := by
      rw [show (2 * P : ℝ) = ((2 * P : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [hfl1, hfl2]
    have hsub : (Finset.Ioc 0 P).filter Nat.Prime ⊆ (Finset.Ioc 0 (2 * P)).filter Nat.Prime := by
      apply Finset.filter_subset_filter
      exact Finset.Ioc_subset_Ioc_right (by omega)
    rw [← Finset.sum_sdiff_eq_sub hsub]
    congr 1
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hp2⟩, hpp⟩, hnot⟩
      refine ⟨⟨?_, hp2⟩, hpp⟩
      by_contra hle
      exact hnot ⟨⟨hpp.pos, by omega⟩, hpp⟩
    · rintro ⟨⟨hp1, hp2⟩, hpp⟩
      exact ⟨⟨⟨by omega, hp2⟩, hpp⟩, fun h => by omega⟩
  have htheta_upper : θ (2 * P : ℝ) - θ (P : ℝ) ≤
      (((Finset.Ioc P (2 * P)).filter Nat.Prime).card : ℝ) * log (2 * P : ℝ) := by
    rw [htheta_eq]
    calc ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, log (2 * P : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpp := (Finset.mem_filter.mp hp).2
            have hp2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
            exact log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hp2)
      _ = (((Finset.Ioc P (2 * P)).filter Nat.Prime).card : ℝ) * log (2 * P : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hlogP_pos]
  nlinarith [htheta_diff, htheta_upper, hlog2P_le_2logP]

end IEANTN.Chebyshev
