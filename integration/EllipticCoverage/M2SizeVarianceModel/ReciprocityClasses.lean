-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# Quadratic-reciprocity 8-class regrouping

Every nonzero squarefree integer `d` is written uniquely as `d = κ * e` with
`κ ∈ {1, -1, 2, -2}` and `e` odd and squarefree.  For an odd prime `p` and
`d = κ * e`, quadratic reciprocity gives

`(d / p) = ε(κ, e % 4, p % 8) * (p / e)`

where the sign `ε` takes the value `±1` and depends only on `κ`, `e % 4` and
`p % 8`.  We also record the elementary Cauchy--Schwarz regrouping over the
resulting eight sign classes.
-/

open scoped NumberTheorySymbols
open Finset

namespace EllipticCoverage.M2SizeVarianceModel

/-! ## Integer squarefree decomposition `d = κ * e` -/

/-- The `2`-part sign of a natural number: `2` if it is even, `1` if odd. -/
def kappaNat (n : ℕ) : ℤ := if Even n then 2 else 1

/-- The odd part of a natural number. -/
def oddPartNat (n : ℕ) : ℕ := if Even n then n / 2 else n

/-- The squarefree `κ`-part of an integer, in `{1, -1, 2, -2}`. -/
def kappaOf (d : ℤ) : ℤ := (if d < 0 then (-1 : ℤ) else 1) * kappaNat d.natAbs

/-- The odd part of an integer. -/
def oddPartOf (d : ℤ) : ℕ := oddPartNat d.natAbs

lemma nat_eq_kappa_oddPart (n : ℕ) :
    (n : ℤ) = kappaNat n * (oddPartNat n : ℤ) := by
  unfold kappaNat oddPartNat
  by_cases hn : Even n
  · rw [ite_eq_left hn, ite_eq_left hn]
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp hn
    have hdiv : n / 2 = k := by omega
    rw [hdiv, hk]; push_cast; ring
  · rw [ite_eq_right hn, ite_eq_right hn]; simp

lemma int_sign_natAbs (d : ℤ) :
    d = (if d < 0 then (-1 : ℤ) else 1) * (d.natAbs : ℤ) := by
  by_cases h : d < 0
  · rw [ite_eq_left h]
    have h2 : (d.natAbs : ℤ) = -d := by
      have hh := Int.natAbs_of_nonneg (a := -d) (by omega)
      rwa [Int.natAbs_neg] at hh
    rw [h2]; ring
  · rw [ite_eq_right h, Int.natAbs_of_nonneg (le_of_not_gt h)]; ring

/-- Every integer decomposes as `d = κ * e` with `e` its odd part. -/
lemma eq_kappa_mul_oddPart (d : ℤ) :
    d = kappaOf d * (oddPartOf d : ℤ) := by
  calc d = (if d < 0 then (-1 : ℤ) else 1) * (d.natAbs : ℤ) := int_sign_natAbs d
    _ = (if d < 0 then (-1 : ℤ) else 1) *
          (kappaNat d.natAbs * (oddPartNat d.natAbs : ℤ)) := by
        rw [nat_eq_kappa_oddPart d.natAbs]
    _ = kappaOf d * (oddPartOf d : ℤ) := by unfold kappaOf oddPartOf; ring

lemma kappaOf_mem (d : ℤ) :
    kappaOf d = 1 ∨ kappaOf d = -1 ∨ kappaOf d = 2 ∨ kappaOf d = -2 := by
  unfold kappaOf kappaNat
  by_cases h : d < 0 <;> by_cases he : Even d.natAbs <;>
    simp [h, he]

lemma oddPartNat_odd {n : ℕ} (hsq : Squarefree n) : Odd (oddPartNat n) := by
  unfold oddPartNat
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    have hnot : ¬ Even (n / 2) := by
      intro hE
      obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp hE
      obtain ⟨j, hj⟩ := hn
      have hdvd : 2 * 2 ∣ n := ⟨k, by omega⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two) hdvd
    exact Nat.not_even_iff_odd.mp hnot
  · rw [ite_eq_right hn]
    exact Nat.not_even_iff_odd.mp hn

lemma oddPartNat_squarefree {n : ℕ} (hsq : Squarefree n) : Squarefree (oddPartNat n) := by
  unfold oddPartNat
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    exact hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp hn))
  · rw [ite_eq_right hn]; exact hsq

lemma oddPartOf_odd {d : ℤ} (hsq : Squarefree d.natAbs) : Odd (oddPartOf d) := by
  unfold oddPartOf; exact oddPartNat_odd hsq

lemma oddPartOf_squarefree {d : ℤ} (hsq : Squarefree d.natAbs) : Squarefree (oddPartOf d) := by
  unfold oddPartOf; exact oddPartNat_squarefree hsq

/-- **Unique squarefree class decomposition.**  A nonzero squarefree integer `d`
is `d = κ * e` with `κ ∈ {1,-1,2,-2}` and `e` odd and squarefree. -/
theorem squarefree_class_decomposition_eq {d : ℤ} (hsq : Squarefree d.natAbs) :
    d = kappaOf d * (oddPartOf d : ℤ) ∧
      (kappaOf d = 1 ∨ kappaOf d = -1 ∨ kappaOf d = 2 ∨ kappaOf d = -2) ∧
      Odd (oddPartOf d) ∧ Squarefree (oddPartOf d) :=
  ⟨eq_kappa_mul_oddPart d, kappaOf_mem d, oddPartOf_odd hsq, oddPartOf_squarefree hsq⟩

/-! ## Signs from quadratic reciprocity -/

lemma half_even_iff_mod4 (e : ℕ) (he : Odd e) : Even (e / 2) ↔ e % 4 = 1 := by
  have h4 : e % 4 = 1 ∨ e % 4 = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp he)
  have hd := Nat.div_add_mod e 2
  constructor
  · rintro ⟨k, hk⟩; omega
  · intro h; exact ⟨e / 4, by omega⟩

lemma even_half_mul_half (e p : ℕ) (he : Odd e) (hp : Odd p) :
    Even ((e / 2) * (p / 2)) ↔ (e % 4 = 1 ∨ p % 4 = 1) := by
  rw [Nat.even_mul, half_even_iff_mod4 e he, half_even_iff_mod4 p hp]

lemma int_neg_one_pow_even {n : ℕ} (h : Even n) : (-1 : ℤ) ^ n = 1 := by
  obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp h
  rw [hk, pow_mul]; norm_num

lemma int_neg_one_pow_odd {n : ℕ} (h : Odd n) : (-1 : ℤ) ^ n = -1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, pow_succ, int_neg_one_pow_even (even_iff_exists_two_mul.mpr ⟨k, rfl⟩)]
  norm_num

/-- The reciprocity sign `(-1)^((e/2)(p/2))`, written using only `e % 4` and `p % 8`. -/
def recipSign (e4 r8 : ℕ) : ℤ :=
  if e4 = 3 ∧ (r8 = 3 ∨ r8 = 7) then -1 else 1

lemma recipSign_eq (e p : ℕ) (he : Odd e) (hp : Odd p) :
    (-1 : ℤ) ^ (e / 2 * (p / 2)) = recipSign (e % 4) (p % 8) := by
  have h4e : e % 4 = 1 ∨ e % 4 = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp he)
  have h4p : p % 4 = 1 ∨ p % 4 = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp)
  have hpmod : p % 4 = (p % 8) % 4 := (Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 8)).symm
  unfold recipSign
  split_ifs with h
  · have hodd : Odd (e / 2 * (p / 2)) :=
      Nat.not_even_iff_odd.mp (by rw [even_half_mul_half e p he hp]; omega)
    rw [int_neg_one_pow_odd hodd]
  · have hev : Even (e / 2 * (p / 2)) := by
      rw [even_half_mul_half e p he hp]; omega
    rw [int_neg_one_pow_even hev]

/-- The value of `(κ / p)` as a function of `κ` and `p % 8`. -/
def kappaChar (κ : ℤ) (r8 : ℕ) : ℤ :=
  if κ = 1 then 1
  else if κ = -1 then (if r8 = 1 ∨ r8 = 5 then 1 else -1)
  else if κ = 2 then (if r8 = 1 ∨ r8 = 7 then 1 else -1)
  else (if r8 = 1 ∨ r8 = 3 then 1 else -1)

/-- The full sign `ε(κ, e % 4, p % 8)`. -/
def epsValue (κ : ℤ) (e4 r8 : ℕ) : ℤ := kappaChar κ r8 * recipSign e4 r8

lemma kappaChar_one (r : ℕ) : kappaChar 1 r = 1 := by norm_num [kappaChar]
lemma kappaChar_neg_one (r : ℕ) :
    kappaChar (-1) r = (if r = 1 ∨ r = 5 then 1 else -1) := by norm_num [kappaChar]
lemma kappaChar_two (r : ℕ) :
    kappaChar 2 r = (if r = 1 ∨ r = 7 then 1 else -1) := by norm_num [kappaChar]
lemma kappaChar_neg_two (r : ℕ) :
    kappaChar (-2) r = (if r = 1 ∨ r = 3 then 1 else -1) := by norm_num [kappaChar]

/-- `(κ / p)` for `κ ∈ {1,-1,2,-2}`, evaluated via the supplementary laws. -/
lemma jacobi_kappa (p : ℕ) (hp : Odd p) (κ : ℤ)
    (hκ : κ = 1 ∨ κ = -1 ∨ κ = 2 ∨ κ = -2) :
    (jacobiSym κ p : ℤ) = kappaChar κ (p % 8) := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  rcases hκ with rfl | rfl | rfl | rfl
  · rw [kappaChar_one]; simp
  · rw [jacobiSym.at_neg_one hp, ZMod.χ₄_nat_eq_if_mod_four p, kappaChar_neg_one]
    simp only [hp2, Nat.one_ne_zero, ite_false]
    have hpmod : p % 4 = (p % 8) % 4 := (Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 8)).symm
    by_cases h : p % 8 = 1 ∨ p % 8 = 5
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rw [jacobiSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight p, kappaChar_two]
    simp only [hp2, Nat.one_ne_zero, ite_false]
  · rw [jacobiSym.at_neg_two hp, ZMod.χ₈'_nat_eq_if_mod_eight p, kappaChar_neg_two]
    simp only [hp2, Nat.one_ne_zero, ite_false]

/-- **Quadratic-reciprocity class identity.**  For an odd prime `p` and `d = κ * e`
with `κ ∈ {1,-1,2,-2}` and `e` odd, the Jacobi symbol `(d / p)` equals
`ε(κ, e % 4, p % 8) * (p / e)`. -/
theorem jacobi_reciprocity_class (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Odd e) (κ : ℤ) (hκ : κ = 1 ∨ κ = -1 ∨ κ = 2 ∨ κ = -2) :
    (jacobiSym (κ * (e : ℤ)) p : ℤ) =
      epsValue κ (e % 4) (p % 8) * jacobiSym (p : ℤ) e := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  rw [jacobiSym.mul_left, jacobi_kappa p hpodd κ hκ,
    jacobiSym.quadratic_reciprocity he hpodd, recipSign_eq e p he hpodd]
  unfold epsValue
  ring

lemma epsValue_eq_one_or_neg_one (κ : ℤ) (e4 r8 : ℕ)
    (hκ : κ = 1 ∨ κ = -1 ∨ κ = 2 ∨ κ = -2) (he4 : e4 = 1 ∨ e4 = 3)
    (hr8 : r8 = 1 ∨ r8 = 3 ∨ r8 = 5 ∨ r8 = 7) :
    epsValue κ e4 r8 = 1 ∨ epsValue κ e4 r8 = -1 := by
  unfold epsValue kappaChar recipSign
  rcases hκ with rfl | rfl | rfl | rfl <;> rcases he4 with rfl | rfl <;>
    rcases hr8 with rfl | rfl | rfl | rfl <;> norm_num

/-! ## Cauchy--Schwarz over the sign classes -/

/-- Cauchy--Schwarz for a finite family of complex numbers. -/
lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} [Fintype ι] (X : ι → ℂ) :
    ‖∑ i, X i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖X i‖ ^ 2 := by
  have hsum : ‖∑ i, X i‖ ≤ ∑ i, ‖X i‖ := norm_sum_le _ _
  have hsq : (∑ i, ‖X i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖X i‖ ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i => ‖X i‖) (α := ℝ))
  have h1 : 0 ≤ ‖∑ i, X i‖ := norm_nonneg _
  have h2 : 0 ≤ ∑ i, ‖X i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  nlinarith

/-- Cauchy--Schwarz for a signed sum of complex classes with signs `±1`. -/
lemma norm_eps_sum_sq_le {ι : Type*} [Fintype ι] (X : ι → ℂ) (ε : ι → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ‖∑ i, (ε i : ℂ) * X i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖X i‖ ^ 2 := by
  have hX : ∀ i, ‖(ε i : ℂ) * X i‖ = ‖X i‖ := by
    intro i; rcases hε i with h | h <;> simp [h]
  have hsum : ‖∑ i, (ε i : ℂ) * X i‖ ≤ ∑ i, ‖X i‖ := by
    calc ‖∑ i, (ε i : ℂ) * X i‖ ≤ ∑ i, ‖(ε i : ℂ) * X i‖ := norm_sum_le _ _
      _ = ∑ i, ‖X i‖ := Finset.sum_congr rfl fun i _ => hX i
  have hsq : (∑ i, ‖X i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖X i‖ ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i => ‖X i‖) (α := ℝ))
  have h1 : 0 ≤ ‖∑ i, (ε i : ℂ) * X i‖ := norm_nonneg _
  have h2 : 0 ≤ ∑ i, ‖X i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  nlinarith

/-- Regrouping a signed sum over `Fin 4 × Fin 8` classes. -/
theorem class_regrouping_bound (X : Fin 4 → Fin 8 → ℂ) (ε : Fin 4 → Fin 8 → ℤ)
    (hε : ∀ r c, ε r c = 1 ∨ ε r c = -1) :
    ‖∑ r, ∑ c, (ε r c : ℂ) * X r c‖ ^ 2 ≤
      (32 : ℝ) * ∑ r, ∑ c, ‖X r c‖ ^ 2 := by
  have h4 : ∀ r : Fin 4,
      ‖∑ c : Fin 8, (ε r c : ℂ) * X r c‖ ^ 2 ≤
        (8 : ℝ) * ∑ c : Fin 8, ‖X r c‖ ^ 2 := by
    intro r
    have := norm_eps_sum_sq_le (X := fun c : Fin 8 => X r c)
      (ε := fun c : Fin 8 => ε r c) (fun c => hε r c)
    simpa using this
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq
    (X := fun r : Fin 4 => ∑ c : Fin 8, (ε r c : ℂ) * X r c)
  have hcard4 : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
  rw [hcard4] at hcs
  calc ‖∑ r, ∑ c, (ε r c : ℂ) * X r c‖ ^ 2
      ≤ 4 * ∑ r : Fin 4, ‖∑ c : Fin 8, (ε r c : ℂ) * X r c‖ ^ 2 := hcs
    _ ≤ 4 * ∑ r : Fin 4, (8 * ∑ c : Fin 8, ‖X r c‖ ^ 2) := by
        gcongr with r
        exact h4 r
    _ = 32 * ∑ r, ∑ c, ‖X r c‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

end EllipticCoverage.M2SizeVarianceModel
