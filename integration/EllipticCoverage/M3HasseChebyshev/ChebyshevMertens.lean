-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

open Finset ArithmeticFunction Nat
open scoped Nat.Prime

namespace EllipticCoverage.M3HasseChebyshev

noncomputable def A (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 n, Λ d / (d : ℝ)

noncomputable def S (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

lemma primepow_sum_eq (n : ℕ) :
    (∑ d ∈ (Finset.Ioc 0 n).filter IsPrimePow, Λ d / (d : ℝ)) =
      ∑ k ∈ Finset.Icc 1 ⌊Real.log (n : ℝ) / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ) ^ k := by
  have hx : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmain := Chebyshev.sum_PrimePow_eq_sum_sum (f := fun d => Λ d / (d : ℝ))
    (x := (n : ℝ)) hx
  rw [show (∑ d ∈ (Finset.Ioc 0 n).filter IsPrimePow, Λ d / (d : ℝ)) =
      (∑ d ∈ (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter IsPrimePow, Λ d / (d : ℝ)) by
    rw [Nat.floor_natCast]]
  rw [hmain]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hkpos : k ≠ 0 := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    omega
  rw [ArithmeticFunction.vonMangoldt_apply_pow hkpos,
    ArithmeticFunction.vonMangoldt_apply_prime hpp]
  norm_cast

lemma A_eq_primepow (n : ℕ) :
    A n = ∑ d ∈ (Finset.Ioc 0 n).filter IsPrimePow, Λ d / (d : ℝ) := by
  rw [A, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : IsPrimePow d
  · simp [h]
  · simp [ArithmeticFunction.vonMangoldt_apply, h]



lemma sum_Icc_one_split {M : Type*} [AddCommMonoid M] (K : ℕ) (hK : 1 ≤ K) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 K, f k = f 1 + ∑ k ∈ Finset.Icc 2 K, f k := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hK]
  have hmem : 1 ∉ Finset.Icc (1 + 1) K := by
    simp only [Finset.mem_Icc]
    omega
  rw [Finset.sum_insert hmem]

lemma inner_bound (p : ℕ) (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ (k + 2)) ≤ 2 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by norm_num) hp)
  have hx0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
  have hx1 : (p : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hp0]
    exact hp1
  have hlt : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ hp0]
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have hposden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hgeom := geom_sum_mul_of_le_one hx1 K
  have hsum_le : ∑ k ∈ Finset.range K, (p : ℝ)⁻¹ ^ k ≤ 2 := by
    have hpow_nonneg : 0 ≤ (p : ℝ)⁻¹ ^ K := pow_nonneg hx0 K
    have hprod_le : (∑ k ∈ Finset.range K, (p : ℝ)⁻¹ ^ k) * (1 - (p : ℝ)⁻¹) ≤ 1 := by
      nlinarith [hgeom, hpow_nonneg]
    have hdiv : (∑ k ∈ Finset.range K, (p : ℝ)⁻¹ ^ k) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
      rw [le_div_iff₀ hposden]
      exact hprod_le
    have hxhalf : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ hp0 (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast hp
    have hbound : 1 / (1 - (p : ℝ)⁻¹) ≤ 2 := by
      rw [div_le_iff₀ hposden]
      nlinarith [hxhalf]
    exact hdiv.trans hbound
  calc
    ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ (k + 2))
        = (p : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range K, (p : ℝ)⁻¹ ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [one_div, inv_pow, pow_add]
          ring
    _ ≤ (p : ℝ)⁻¹ ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = 2 / (p : ℝ) ^ 2 := by rw [inv_pow]; ring

lemma inner_bound_Icc (p : ℕ) (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1 / (p : ℝ) ^ k) ≤ 2 / (p : ℝ) ^ 2 := by
  rw [show Finset.Icc 2 K = Finset.Ico 2 (K + 1) by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega]
  rw [Finset.sum_Ico_eq_sum_range]
  simpa [add_comm, add_left_comm, add_assoc] using inner_bound p hp (K + 1 - 2)

lemma log_term (p : ℕ) (hp : 2 ≤ p) :
    2 * Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ 4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have hlog : Real.log (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
    Real.log_le_rpow_div hp0.le (by norm_num)
  have hsqrt : (p : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
  have hlog' : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    nlinarith [hlog]
  have hpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one, hsqrt]
  rw [hpow]
  have hspos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  field_simp [hp0.ne', hspos.ne']
  nlinarith [hlog', Real.sq_sqrt hp0.le]



lemma E_le_tsum (n : ℕ) (hn : 2 ≤ n) :
    A n - S n ≤ ∑' m : ℕ, 4 / (m : ℝ) ^ ((3 : ℝ) / 2) := by
  let K := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
  let inner : ℕ → ℝ := fun k =>
    ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) ^ k
  have hK1 : 1 ≤ K := by
    dsimp [K]
    rw [Nat.one_le_floor_iff]
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    simpa using (Real.log_le_log (x := (2 : ℝ)) (y := (n : ℝ))
      (by norm_num) (by exact_mod_cast hn))
  have hA : A n = ∑ k ∈ Finset.Icc 1 K, inner k := by
    rw [A_eq_primepow, primepow_sum_eq]
  have hinner1 : inner 1 = S n := by
    simp [inner, S, Real.rpow_one, Nat.floor_natCast]
  have hE : A n - S n = ∑ k ∈ Finset.Icc 2 K, inner k := by
    rw [hA, sum_Icc_one_split K hK1 inner, hinner1]
    ring
  let Nset : Finset ℕ := (Finset.Ioc 0 n).filter Nat.Prime
  have hsubset : ∀ k ∈ Finset.Icc 2 K,
      (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime ⊆ Nset := by
    intro k hk p hp
    change p ∈ (Finset.Ioc 0 n).filter Nat.Prime
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (by norm_num) hk2)
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
    have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hkpos]
      exact hk1
    have hrpow : (n : ℝ) ^ ((1 : ℝ) / k) ≤ (n : ℝ) :=
      Real.rpow_le_self_of_one_le hn1 hexp
    calc p ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / k)⌋₊ := hp.1.2
      _ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono hrpow
      _ = n := Nat.floor_natCast n
  have hstep1 : ∑ k ∈ Finset.Icc 2 K, inner k ≤
      ∑ k ∈ Finset.Icc 2 K, ∑ p ∈ Nset, Real.log (p : ℝ) / (p : ℝ) ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum_of_subset_of_nonneg (hsubset k hk)
    intro p hpN hpk
    have hpp : p.Prime := (Finset.mem_filter.mp hpN).2
    have hp2 : 2 ≤ p := hpp.two_le
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp2)
    exact div_nonneg (Real.log_nonneg hp1) (by positivity)
  have hinner_le : ∀ p ∈ Nset, ∑ k ∈ Finset.Icc 2 K, Real.log (p : ℝ) / (p : ℝ) ^ k ≤
      4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
    intro p hpN
    have hpp : p.Prime := (Finset.mem_filter.mp hpN).2
    have hp2 : 2 ≤ p := hpp.two_le
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp2)
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    have hterm : Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ 2 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
      have h := log_term p hp2
      have h2 : 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
          4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        convert h using 1; ring
      calc
        Real.log (p : ℝ) / (p : ℝ) ^ 2
            = (2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) / 2 := by ring
        _ ≤ (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) / 2 :=
              div_le_div_of_nonneg_right h2 (by norm_num)
        _ = 2 / (p : ℝ) ^ ((3 : ℝ) / 2) := by ring
    calc
      ∑ k ∈ Finset.Icc 2 K, Real.log (p : ℝ) / (p : ℝ) ^ k
          = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 K, (1 / (p : ℝ) ^ k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ ≤ Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (inner_bound_Icc p hp2 K) hlog_nonneg
      _ = 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by ring
      _ ≤ 2 * (2 / (p : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hterm (by norm_num)
      _ = 4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by ring
  have hsumm : Summable (fun m : ℕ => 4 / (m : ℝ) ^ ((3 : ℝ) / 2)) := by
    have h : Summable (fun m : ℕ => ((m : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    simpa [div_eq_mul_inv] using h.mul_left 4
  have htsum : ∑ p ∈ Nset, 4 / (p : ℝ) ^ ((3 : ℝ) / 2) ≤
      ∑' m : ℕ, 4 / (m : ℝ) ^ ((3 : ℝ) / 2) :=
    hsumm.sum_le_tsum Nset (fun p _ => by positivity)
  calc
    A n - S n = ∑ k ∈ Finset.Icc 2 K, inner k := hE
    _ ≤ ∑ k ∈ Finset.Icc 2 K, ∑ p ∈ Nset, Real.log (p : ℝ) / (p : ℝ) ^ k := hstep1
    _ = ∑ p ∈ Nset, ∑ k ∈ Finset.Icc 2 K, Real.log (p : ℝ) / (p : ℝ) ^ k :=
          Finset.sum_comm
    _ ≤ ∑ p ∈ Nset, 4 / (p : ℝ) ^ ((3 : ℝ) / 2) :=
          Finset.sum_le_sum hinner_le
    _ ≤ ∑' m : ℕ, 4 / (m : ℝ) ^ ((3 : ℝ) / 2) := htsum



lemma log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [← Real.sum_log_eq_log_factorial]
  have h1 : ∀ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ) = ∑ d ∈ k.divisors, Λ d :=
    fun k _ => ArithmeticFunction.vonMangoldt_sum.symm
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comm' (t' := Finset.Ioc 0 n) (s' := fun d => (Finset.Ioc 0 n).filter (fun k => d ∣ k))]
  · apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  · intro k d
    simp only [Finset.mem_Ioc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hk0, hkn⟩, hdk, -⟩
      exact ⟨⟨⟨hk0, hkn⟩, hdk⟩, Nat.pos_of_dvd_of_pos hdk hk0, (Nat.le_of_dvd hk0 hdk).trans hkn⟩
    · rintro ⟨⟨⟨hk0, hkn⟩, hdk⟩, -⟩
      exact ⟨⟨hk0, hkn⟩, hdk, hk0.ne'⟩

lemma A_ge_log_sub_one (n : ℕ) (hn : 1 ≤ n) : Real.log (n : ℝ) - 1 ≤ A n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_lower : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤
      ∑ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ) := by
    simpa using Real.le_sum_log_nat n
  have hsum_eq : ∑ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ) =
      ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
    rw [Real.sum_log_eq_log_factorial, log_factorial_eq_sum_vonMangoldt]
  have hcast : ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) ≤
      ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n : ℝ) / (d : ℝ)) := by
    apply Finset.sum_le_sum
    intro d _
    exact mul_le_mul_of_nonneg_left (Nat.cast_div_le) ArithmeticFunction.vonMangoldt_nonneg
  have hmul : ∑ d ∈ Finset.Ioc 0 n, Λ d * ((n : ℝ) / (d : ℝ)) = (n : ℝ) * A n := by
    rw [A, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by
      have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      exact_mod_cast (Nat.ne_of_gt hd1)
    field_simp [hd0]
  have hbound : (n : ℝ) * (Real.log (n : ℝ) - 1) ≤ (n : ℝ) * A n := by
    nlinarith [hlog_lower, hsum_eq, hcast, hmul]
  exact le_of_mul_le_mul_left hbound hnpos



lemma S_ge_log_sub (n : ℕ) (hn : 2 ≤ n) :
    S n ≥ Real.log (n : ℝ) - (1 + ∑' m : ℕ, 4 / (m : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hA := A_ge_log_sub_one n (le_trans (by norm_num) hn)
  have hE := E_le_tsum n hn
  linarith



lemma hasse_diff_bound (p : ℕ) (hp : 2 ≤ p) :
    1 / (p : ℝ) - 1 / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)) ≤
      3 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by norm_num) hp)
  have hspos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hdenpos : 0 < (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by positivity
  have hden_ge : (p : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
    nlinarith [hspos]
  have hsqrt : (p : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (p : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one, hsqrt]
  rw [hpow]
  field_simp [hp0.ne', hdenpos.ne', hspos.ne']
  nlinarith [hspos, Real.sq_sqrt hp0.le]

lemma hasse_log_bound (p : ℕ) (hp : 2 ≤ p) :
    Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have h := Real.log_le_rpow_div hp0.le (show (0 : ℝ) < 1 / 4 by norm_num)
  have h4 : (p : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
    field_simp
  linarith

lemma hasse_term_bound (p : ℕ) (hp : 2 ≤ p) :
    Real.log (p : ℝ) / (p : ℝ) -
        Real.log (p : ℝ) / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)) ≤
      12 / (p : ℝ) ^ ((5 : ℝ) / 4) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by norm_num) hp)
  have hspos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hdenpos : 0 < (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hdiff := hasse_diff_bound p hp
  have hdiff_nonneg : 0 ≤ 1 / (p : ℝ) -
      1 / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)) := by
    field_simp [hp0.ne', hdenpos.ne']
    nlinarith [hspos]
  have hlog := hasse_log_bound p hp
  have hsqrt : (p : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (p : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hpow3 : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one, hsqrt]
  have hpow5 : (p : ℝ) ^ ((5 : ℝ) / 4) = (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) := by
    rw [show (5 : ℝ) / 4 = 1 + (1 : ℝ) / 4 by norm_num, Real.rpow_add hp0, Real.rpow_one,
      mul_comm]
  calc
    Real.log (p : ℝ) / (p : ℝ) -
        Real.log (p : ℝ) / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ))
        = Real.log (p : ℝ) *
            (1 / (p : ℝ) - 1 / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ))) := by ring
    _ ≤ Real.log (p : ℝ) * (3 / (p : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hdiff hlog_nonneg
    _ ≤ (4 * (p : ℝ) ^ ((1 : ℝ) / 4)) * (3 / (p : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = 12 / (p : ℝ) ^ ((5 : ℝ) / 4) := by
          have hsq : ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (p : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
            norm_num
            rw [hsqrt]
          rw [hpow3, hpow5]
          field_simp [hp0.ne', hspos.ne']
          nlinarith [hsq]



lemma hasse_sum_ge (P : ℕ) (hP : 2 ≤ P) :
    (∑ p ∈ (Finset.Ioc 0 P).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ))) ≥
      Real.log (P : ℝ) -
        (1 + (∑' m : ℕ, 4 / (m : ℝ) ^ ((3 : ℝ) / 2)) +
          (∑' m : ℕ, 12 / (m : ℝ) ^ ((5 : ℝ) / 4))) := by
  let D := ∑ p ∈ (Finset.Ioc 0 P).filter Nat.Prime,
    (Real.log (p : ℝ) / (p : ℝ) -
      Real.log (p : ℝ) / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)))
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    apply Finset.sum_nonneg
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ p := hpp.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
    have hdenpos : 0 < (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by positivity
    have hden_ge : (p : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
      nlinarith [Real.sqrt_pos.mpr hp0]
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) hp2))
    rw [div_sub_div _ _ hp0.ne' hdenpos.ne']
    apply div_nonneg
    · have hnum : Real.log (p : ℝ) * ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)) -
          (p : ℝ) * Real.log (p : ℝ) = Real.log (p : ℝ) * (1 + 2 * Real.sqrt (p : ℝ)) := by
        ring
      rw [hnum]
      exact mul_nonneg hlog_nonneg (by positivity)
    · positivity
  have hD_le : D ≤ ∑' m : ℕ, 12 / (m : ℝ) ^ ((5 : ℝ) / 4) := by
    have hpoint : ∀ p ∈ (Finset.Ioc 0 P).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) -
          Real.log (p : ℝ) / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)) ≤
        12 / (p : ℝ) ^ ((5 : ℝ) / 4) := by
      intro p hp
      exact hasse_term_bound p (Finset.mem_filter.mp hp).2.two_le
    have hsumm : Summable (fun m : ℕ => 12 / (m : ℝ) ^ ((5 : ℝ) / 4)) := by
      have h : Summable (fun m : ℕ => ((m : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      simpa [div_eq_mul_inv] using h.mul_left 12
    calc
      D ≤ ∑ p ∈ (Finset.Ioc 0 P).filter Nat.Prime, 12 / (p : ℝ) ^ ((5 : ℝ) / 4) := by
            dsimp [D]
            exact Finset.sum_le_sum hpoint
      _ ≤ ∑' m : ℕ, 12 / (m : ℝ) ^ ((5 : ℝ) / 4) :=
            hsumm.sum_le_tsum _ (fun p _ => by positivity)
  have hsplit : (∑ p ∈ (Finset.Ioc 0 P).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ))) = S P - D := by
    dsimp [D, S]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hS := S_ge_log_sub P hP
  linarith



lemma S_eq_prime_part (n : ℕ) :
    (∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Λ p * ((n / p : ℕ) : ℝ))
      = ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
          Real.log (p : ℝ) * ((n / p : ℕ) : ℝ) := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]

lemma prime_sum_lower (n : ℕ) :
    (n : ℝ) * (∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ)) - Chebyshev.theta n
      ≤ ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
          Λ p * ((n / p : ℕ) : ℝ) := by
  have htheta : Chebyshev.theta n = ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
    simp [Chebyshev.theta]
  rw [htheta, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hpos : (0:ℝ) < p := by exact_mod_cast hpp.pos
  have hdiv : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    have h1 : (n : ℝ) = p * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have h3 : ((n % p : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.mod_lt n hpp.pos).le
    nlinarith
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
  calc
    (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = Real.log (p : ℝ) * ((n : ℝ) / (p : ℝ) - 1) := by ring
    _ ≤ Real.log (p : ℝ) * ((n / p : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_left hdiv (Real.log_nonneg (by exact_mod_cast hpp.one_le))

lemma theta_le_log4 (n : ℕ) : Chebyshev.theta n ≤ Real.log 4 * (n : ℝ) :=
  Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)

lemma S_le (n : ℕ) (hn : 1 ≤ n) :
    S n ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hfac : Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    calc
      Real.log (n ! : ℝ) = ∑ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ) := by
        rw [Real.sum_log_eq_log_factorial]
      _ ≤ ∑ _k ∈ Finset.Ioc 0 n, Real.log (n : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        exact Real.log_le_log (by exact_mod_cast (Finset.mem_Ioc.mp hk).1)
          (by exact_mod_cast (Finset.mem_Ioc.mp hk).2)
      _ = (n : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        norm_num
  have hsplit : Real.log (n ! : ℝ) = ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        Λ p * ((n / p : ℕ) : ℝ)
      + ∑ d ∈ (Finset.Ioc 0 n).filter (fun d => ¬ d.Prime), Λ d * ((n / d : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum_vonMangoldt, ← Finset.sum_filter_add_sum_filter_not
      (Finset.Ioc 0 n) Nat.Prime]
  have hnonneg : 0 ≤ ∑ d ∈ (Finset.Ioc 0 n).filter (fun d => ¬ d.Prime),
        Λ d * ((n / d : ℕ) : ℝ) := by
    apply Finset.sum_nonneg
    intro d _
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hpr : (n : ℝ) * S n - Chebyshev.theta n
      ≤ ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Λ p * ((n / p : ℕ) : ℝ) := by
    simpa [S] using prime_sum_lower n
  have htheta := theta_le_log4 n
  have : (n : ℝ) * S n ≤ (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hnpos



lemma sum_log_primeFactors_le_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hprod_dvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
  have hprod_pos_nat : 0 < ∏ p ∈ N.primeFactors, p := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.pos_of_mem_primeFactors hp
  have hprod_le : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by exact_mod_cast hN) hprod_dvd
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast hprod_pos_nat
  have hlog := Real.log_le_log hprod_pos hprod_le
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · simpa using hlog
  · intro p hp
    exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'

lemma prime_divisors_log_div_p_le :
    ∃ C : ℝ, ∀ N : ℕ, N ≥ 1 →
      ∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log (2 + Real.log (N : ℝ)) + C := by
  refine ⟨5, ?_⟩
  intro N hN
  by_cases hN1 : N = 1
  · subst N
    simp only [Nat.primeFactors_one, Finset.sum_empty]
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    norm_num
    linarith
  by_cases hN2 : N = 2
  · subst N
    have hpf : (2 : ℕ).primeFactors = {2} := by
      simpa using Nat.primeFactors_prime_pow (p := 2) (k := 1) (by norm_num) (by norm_num)
    rw [hpf, Finset.sum_singleton]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h ⊢
      exact h
    have hpos : 0 < Real.log (2 + Real.log (2 : ℝ)) := by
      apply Real.log_pos
      have : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      linarith
    nlinarith
  have hN3 : 3 ≤ N := by omega
  let L : ℝ := Real.log (N : ℝ)
  have hL1 : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hN3)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let n : ℕ := ⌊L⌋₊
  have hn1 : 1 ≤ n := by
    dsimp [n]
    rw [Nat.one_le_floor_iff]
    exact hL1
  have hnle : (n : ℝ) ≤ L := by
    dsimp [n]
    exact Nat.floor_le hLpos.le
  have hlog_floor_le : Real.log (n : ℝ) ≤ Real.log L := by
    apply Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1))
    exact hnle
  let small : Finset ℕ := N.primeFactors.filter (fun p => p ≤ n)
  let large : Finset ℕ := N.primeFactors.filter (fun p => ¬ p ≤ n)
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (p : ℝ)
  have hsplit : ∑ p ∈ N.primeFactors, f p = ∑ p ∈ small, f p + ∑ p ∈ large, f p := by
    dsimp [small, large]
    rw [← Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p => p ≤ n)]
  have hsmall_le : ∑ p ∈ small, f p ≤ S n := by
    dsimp [small, f, S]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hpN : p ∈ N.primeFactors := hp.1
      have hpn : p ≤ n := hp.2
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hpN).1
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hpp.pos, hpn⟩, hpp⟩
    · intro p hp hps
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by positivity)
  have hsmall_upper : ∑ p ∈ small, f p ≤ Real.log (2 + L) + Real.log 4 := by
    have hS := S_le n hn1
    have hlogL_le : Real.log L ≤ Real.log (2 + L) := by
      apply Real.log_le_log hLpos
      linarith
    linarith
  have hlarge_le : ∑ p ∈ large, f p ≤ 1 := by
    have hstep : ∑ p ∈ large, f p ≤ ∑ p ∈ large, Real.log (p : ℝ) / L := by
      apply Finset.sum_le_sum
      intro p hp
      have hpall : p ∈ N.primeFactors := (Finset.mem_filter.mp hp).1
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hpall).1
      have hpn : n < p := by
        have : ¬ p ≤ n := (Finset.mem_filter.mp hp).2
        omega
      have hLp : L < (p : ℝ) := by
        have hfloor_lt : L < (n : ℝ) + 1 := by
          dsimp [n]
          exact Nat.lt_floor_add_one L
        have hpn' : (n : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hpn
        linarith
      have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact div_le_div_of_nonneg_left hlog_nonneg hLpos hLp.le
    have hstep2 : ∑ p ∈ large, Real.log (p : ℝ) / L =
        (1 / L) * ∑ p ∈ large, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    have hlarge_sub : ∑ p ∈ large, Real.log (p : ℝ) ≤
        ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
      dsimp [large]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
    have hall := sum_log_primeFactors_le_log N hN
    have hmul : (1 / L) * ∑ p ∈ large, Real.log (p : ℝ) ≤ (1 / L) * L := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · positivity
    have hone : (1 / L) * L = 1 := by
      field_simp [hLpos.ne']
    linarith
  have hlog4 : Real.log 4 + 1 ≤ 5 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h ⊢
    linarith
  rw [hsplit]
  dsimp [L] at hsmall_upper hlarge_le ⊢
  linarith

lemma theta_nat_eq_sum (x : ℕ) :
    Chebyshev.theta (x : ℝ) =
      ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [Chebyshev.theta]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Nat.floor_natCast]
  constructor
  · rintro ⟨⟨hp0, hpx⟩, hpp⟩
    exact ⟨⟨Nat.succ_le_of_lt hp0, hpx⟩, hpp⟩
  · rintro ⟨⟨hp1, hpx⟩, hpp⟩
    exact ⟨⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hp1, hpx⟩, hpp⟩

theorem chebyshev_theta_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log (p : ℝ) ≤ C * (x : ℝ) := by
  refine ⟨Real.log 4, Real.log_pos (by norm_num), ?_⟩
  intro x
  rw [← theta_nat_eq_sum x]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x)


lemma filter_Ioc_zero_eq_filter_Icc_two (P : ℕ) :
    (Finset.Ioc 0 P).filter Nat.Prime = (Finset.Icc 2 P).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp0, hpP⟩, hpp⟩
    exact ⟨⟨hpp.two_le, hpP⟩, hpp⟩
  · rintro ⟨⟨hp2, hpP⟩, hpp⟩
    exact ⟨⟨by omega, hpP⟩, hpp⟩

theorem mertens_log_div_p_ge :
    ∃ C : ℝ, ∀ P ≥ 2,
      ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≥
        Real.log (P : ℝ) - C := by
  refine ⟨1 + ∑' m : ℕ, 4 / (m : ℝ) ^ ((3 : ℝ) / 2), ?_⟩
  intro P hP
  rw [← filter_Ioc_zero_eq_filter_Icc_two P]
  simpa [S] using S_ge_log_sub P hP

theorem mertens_log_div_hasse_ge :
    ∃ C : ℝ, ∀ P ≥ 2,
      ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)) ≥
        Real.log (P : ℝ) - C := by
  refine ⟨1 + (∑' m : ℕ, 4 / (m : ℝ) ^ ((3 : ℝ) / 2)) +
      (∑' m : ℕ, 12 / (m : ℝ) ^ ((5 : ℝ) / 4)), ?_⟩
  intro P hP
  rw [← filter_Ioc_zero_eq_filter_Icc_two P]
  simpa [S] using hasse_sum_ge P hP

end EllipticCoverage.M3HasseChebyshev
