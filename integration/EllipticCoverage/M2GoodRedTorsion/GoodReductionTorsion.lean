-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.

# Good-reduction torsion without Mazur

For a short Weierstrass curve `y² = x³ + A x + B` over a field equipped
with an additive valuation `v` into `WithTop ℤ`, this file proves the
elementary duplication-valuation argument:

if `v x < 0`, `v A ≥ 0`, `v B ≥ 0`, and `v 2 = 0`, then the
`x`-coordinate of every iterated doubling still has valuation `v x`.
Consequently no affine point in the kernel of reduction can be killed by
iterated doubling (in particular, no point in the kernel has order a power
of two). The special case `v x = -2r` is also recorded.
-/
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Tactic

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace EllipticCoverage.M2GoodRedTorsion

variable {K : Type*} [Field K]

/-- Move a coefficient across an `WithTop ℤ` addition. -/
lemma WithTop.add_coe_eq_coe {a : WithTop ℤ} {b c : ℤ}
    (h : a + ((b : ℤ) : WithTop ℤ) = ((c : ℤ) : WithTop ℤ)) :
    a = (((c - b : ℤ)) : WithTop ℤ) := by
  cases a with
  | top => simp at h
  | coe a =>
      rw [← WithTop.coe_add, WithTop.coe_inj] at h
      rw [WithTop.coe_inj]
      omega

/-- Valuation of the duplication numerator. -/
lemma val_num_short
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    v (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2)
      = (((-(8 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  have hv4 : v (4 : K) = 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num, v.map_mul, hv2, zero_add]
  have hv8 : v (8 : K) = 0 := by
    rw [show (8 : K) = 4 * 2 by norm_num, v.map_mul, hv4, hv2, zero_add]
  have hx2 : v (x ^ 2) = (((-(4 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have hx4 : v (x ^ 4) = (((-(8 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have h2Ax2 : v (2 * A * x ^ 2)
      = v A + (((-(4 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, v.map_mul, hv2, zero_add, hx2]
  have h8Bx : v (8 * B * x)
      = v B + (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, v.map_mul, hv8, zero_add, hx]
  have hA2 : v (A ^ 2) = v A + v A := by
    rw [pow_two, v.map_mul]
  have h84 : (((-(8 * (r : ℤ))) : ℤ) : WithTop ℤ)
      < (((-(4 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h82 : (((-(8 * (r : ℤ))) : ℤ) : WithTop ℤ)
      < (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h80 : (((-(8 * (r : ℤ))) : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := by
    rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp]
    rw [WithTop.coe_lt_coe]
    omega
  have h1 : v (x ^ 4) < v (2 * A * x ^ 2) := by
    rw [hx4, h2Ax2]
    exact lt_of_lt_of_le h84
      (by simpa [add_comm] using add_le_add_right hA (((-(4 * (r : ℤ))) : ℤ) : WithTop ℤ))
  have h2 : v (x ^ 4) < v (8 * B * x) := by
    rw [hx4, h8Bx]
    exact lt_of_lt_of_le h82
      (by simpa [add_comm] using add_le_add_right hB (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ))
  have h3 : v (x ^ 4) < v (A ^ 2) := by
    rw [hx4, hA2]
    exact lt_of_lt_of_le h80 (by
      have : (0 : WithTop ℤ) ≤ v A + v A := by
        simpa using add_le_add hA hA
      exact this)
  let t1 := x ^ 4 - 2 * A * x ^ 2
  let t2 := t1 - 8 * B * x
  let t3 := t2 + A ^ 2
  have ht1 : v t1 = v (x ^ 4) := by
    dsimp [t1]
    exact v.map_sub_eq_of_lt_left h1
  have ht2 : v t2 = v (x ^ 4) := by
    dsimp [t2]
    rw [v.map_sub_eq_of_lt_left (by rwa [ht1])]
    exact ht1
  have ht3 : v t3 = v (x ^ 4) := by
    dsimp [t3]
    rw [v.map_add_eq_of_lt_left (by rwa [ht2])]
    exact ht2
  change v t3 = (((-(8 * (r : ℤ))) : ℤ) : WithTop ℤ)
  rw [ht3, hx4]

lemma val_num_neg
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0)
    (hx : v x = (z : WithTop ℤ)) :
    v (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2)
      = ((4 * z : ℤ) : WithTop ℤ) := by
  have hv4 : v (4 : K) = 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num, v.map_mul, hv2, zero_add]
  have hv8 : v (8 : K) = 0 := by
    rw [show (8 : K) = 4 * 2 by norm_num, v.map_mul, hv4, hv2, zero_add]
  have hx2 : v (x ^ 2) = ((2 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have hx4 : v (x ^ 4) = ((4 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have h2Ax2 : v (2 * A * x ^ 2)
      = v A + ((2 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, v.map_mul, hv2, zero_add, hx2]
  have h8Bx : v (8 * B * x)
      = v B + (z : WithTop ℤ) := by
    rw [v.map_mul, v.map_mul, hv8, zero_add, hx]
  have hA2 : v (A ^ 2) = v A + v A := by
    rw [pow_two, v.map_mul]
  have h42 : ((4 * z : ℤ) : WithTop ℤ) < ((2 * z : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h41 : ((4 * z : ℤ) : WithTop ℤ) < (z : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h40 : ((4 * z : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := by
    rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp]
    rw [WithTop.coe_lt_coe]
    omega
  have h1 : v (x ^ 4) < v (2 * A * x ^ 2) := by
    rw [hx4, h2Ax2]
    exact lt_of_lt_of_le h42
      (by simpa [add_comm] using add_le_add_right hA ((2 * z : ℤ) : WithTop ℤ))
  have h2 : v (x ^ 4) < v (8 * B * x) := by
    rw [hx4, h8Bx]
    exact lt_of_lt_of_le h41
      (by simpa [add_comm] using add_le_add_right hB (z : WithTop ℤ))
  have h3 : v (x ^ 4) < v (A ^ 2) := by
    rw [hx4, hA2]
    exact lt_of_lt_of_le h40 (by
      have : (0 : WithTop ℤ) ≤ v A + v A := by
        simpa using add_le_add hA hA
      exact this)
  let t1 := x ^ 4 - 2 * A * x ^ 2
  let t2 := t1 - 8 * B * x
  let t3 := t2 + A ^ 2
  have ht1 : v t1 = v (x ^ 4) := by
    dsimp [t1]
    exact v.map_sub_eq_of_lt_left h1
  have ht2 : v t2 = v (x ^ 4) := by
    dsimp [t2]
    rw [v.map_sub_eq_of_lt_left (by rwa [ht1])]
    exact ht1
  have ht3 : v t3 = v (x ^ 4) := by
    dsimp [t3]
    rw [v.map_add_eq_of_lt_left (by rwa [ht2])]
    exact ht2
  change v t3 = ((4 * z : ℤ) : WithTop ℤ)
  rw [ht3, hx4]

/-- Valuation of the duplication denominator. -/
lemma val_den_short
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    v (4 * x ^ 3 + 4 * A * x + 4 * B)
      = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  have hv4 : v (4 : K) = 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num, v.map_mul, hv2, zero_add]
  have hx3 : v (x ^ 3) = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have h4x3 : v (4 * x ^ 3) = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, hv4, zero_add, hx3]
  have h4Ax : v (4 * A * x)
      = v A + (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, v.map_mul, hv4, zero_add, hx]
  have h4B : v (4 * B) = v B := by
    rw [v.map_mul, hv4, zero_add]
  have h2m6 : (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ)
      < (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h60 : (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := by
    rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp]
    rw [WithTop.coe_lt_coe]
    omega
  have h1 : v (4 * x ^ 3) < v (4 * A * x) := by
    rw [h4x3, h4Ax]
    exact lt_of_lt_of_le h2m6
      (by simpa [add_comm] using add_le_add_right hA (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ))
  have h2 : v (4 * x ^ 3) < v (4 * B) := by
    rw [h4x3, h4B]
    exact lt_of_lt_of_le h60 hB
  let t1 := 4 * x ^ 3 + 4 * A * x
  let t2 := t1 + 4 * B
  have ht1 : v t1 = v (4 * x ^ 3) := by
    dsimp [t1]
    exact v.map_add_eq_of_lt_left h1
  have ht2 : v t2 = v (4 * x ^ 3) := by
    dsimp [t2]
    rw [v.map_add_eq_of_lt_left (by rwa [ht1])]
    exact ht1
  change v t2 = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ)
  rw [ht2, h4x3]

lemma val_den_neg
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0)
    (hx : v x = (z : WithTop ℤ)) :
    v (4 * x ^ 3 + 4 * A * x + 4 * B)
      = ((3 * z : ℤ) : WithTop ℤ) := by
  have hv4 : v (4 : K) = 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num, v.map_mul, hv2, zero_add]
  have hx3 : v (x ^ 3) = ((3 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have h4x3 : v (4 * x ^ 3) = ((3 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, hv4, zero_add, hx3]
  have h4Ax : v (4 * A * x)
      = v A + (z : WithTop ℤ) := by
    rw [v.map_mul, v.map_mul, hv4, zero_add, hx]
  have h4B : v (4 * B) = v B := by
    rw [v.map_mul, hv4, zero_add]
  have h31 : ((3 * z : ℤ) : WithTop ℤ) < (z : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h30 : ((3 * z : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := by
    rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp]
    rw [WithTop.coe_lt_coe]
    omega
  have h1 : v (4 * x ^ 3) < v (4 * A * x) := by
    rw [h4x3, h4Ax]
    exact lt_of_lt_of_le h31
      (by simpa [add_comm] using add_le_add_right hA (z : WithTop ℤ))
  have h2 : v (4 * x ^ 3) < v (4 * B) := by
    rw [h4x3, h4B]
    exact lt_of_lt_of_le h30 hB
  let t1 := 4 * x ^ 3 + 4 * A * x
  let t2 := t1 + 4 * B
  have ht1 : v t1 = v (4 * x ^ 3) := by
    dsimp [t1]
    exact v.map_add_eq_of_lt_left h1
  have ht2 : v t2 = v (4 * x ^ 3) := by
    dsimp [t2]
    rw [v.map_add_eq_of_lt_left (by rwa [ht1])]
    exact ht1
  change v t2 = ((3 * z : ℤ) : WithTop ℤ)
  rw [ht2, h4x3]

/-- Valuation of the short-Weierstrass duplication quotient. -/
lemma val_div_short
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    v ((x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) /
        (4 * x ^ 3 + 4 * A * x + 4 * B))
      = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  have hnum := val_num_short v hv2 hA hB hr hx
  have hdenv := val_den_short v hv2 hA hB hr hx
  rw [v.map_div, hnum, hdenv, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    WithTop.coe_inj]
  ring

/-- Valuation of `x³ + A x + B`. -/
lemma val_rhs_short
    (v : AddValuation K (WithTop ℤ))
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    v (x ^ 3 + A * x + B) = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  have hx3 : v (x ^ 3) = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have hAx : v (A * x) = v A + (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, hx]
  have h2m6 : (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ)
      < (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h60 : (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := by
    rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp]
    rw [WithTop.coe_lt_coe]
    omega
  have h1 : v (x ^ 3) < v (A * x) := by
    rw [hx3, hAx]
    exact lt_of_lt_of_le h2m6
      (by simpa [add_comm] using add_le_add_right hA (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ))
  have h2 : v (x ^ 3) < v B := by
    rw [hx3]
    exact lt_of_lt_of_le h60 hB
  let t1 := x ^ 3 + A * x
  let t2 := t1 + B
  have ht1 : v t1 = v (x ^ 3) := by
    dsimp [t1]
    exact v.map_add_eq_of_lt_left h1
  have ht2 : v t2 = v (x ^ 3) := by
    dsimp [t2]
    rw [v.map_add_eq_of_lt_left (by rwa [ht1])]
    exact ht1
  change v t2 = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ)
  rw [ht2, hx3]

lemma val_rhs_neg
    (v : AddValuation K (WithTop ℤ))
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0)
    (hx : v x = (z : WithTop ℤ)) :
    v (x ^ 3 + A * x + B) = ((3 * z : ℤ) : WithTop ℤ) := by
  have hx3 : v (x ^ 3) = ((3 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hx]
    simp only [← WithTop.coe_nsmul]
    rw [WithTop.coe_inj]
    ring
  have hAx : v (A * x) = v A + (z : WithTop ℤ) := by
    rw [v.map_mul, hx]
  have h31 : ((3 * z : ℤ) : WithTop ℤ) < (z : WithTop ℤ) := by
    rw [WithTop.coe_lt_coe]
    omega
  have h30 : ((3 * z : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := by
    rw [show (0 : WithTop ℤ) = (((0 : ℤ)) : WithTop ℤ) by simp]
    rw [WithTop.coe_lt_coe]
    omega
  have h1 : v (x ^ 3) < v (A * x) := by
    rw [hx3, hAx]
    exact lt_of_lt_of_le h31
      (by simpa [add_comm] using add_le_add_right hA (z : WithTop ℤ))
  have h2 : v (x ^ 3) < v B := by
    rw [hx3]
    exact lt_of_lt_of_le h30 hB
  let t1 := x ^ 3 + A * x
  let t2 := t1 + B
  have ht1 : v t1 = v (x ^ 3) := by
    dsimp [t1]
    exact v.map_add_eq_of_lt_left h1
  have ht2 : v t2 = v (x ^ 3) := by
    dsimp [t2]
    rw [v.map_add_eq_of_lt_left (by rwa [ht1])]
    exact ht1
  change v t2 = ((3 * z : ℤ) : WithTop ℤ)
  rw [ht2, hx3]

/-- On a short Weierstrass curve, `v y = -3r` whenever `v x = -2r`. -/
lemma val_y_of_equation
    (v : AddValuation K (WithTop ℤ))
    {A B x y : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ))
    (heq : y ^ 2 = x ^ 3 + A * x + B) :
    v y = (((-(3 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  have hrhs := val_rhs_short v hA hB hr hx
  have hy2 : v (y ^ 2) = (((-(6 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
    rw [heq, hrhs]
  rw [v.map_pow] at hy2
  cases hvy : v y with
  | top =>
      rw [hvy] at hy2
      rw [show (2 : ℕ) • (⊤ : WithTop ℤ) = ⊤ from rfl] at hy2
      exact (WithTop.top_ne_coe hy2).elim
  | coe z =>
      rw [hvy] at hy2
      simp only [← WithTop.coe_nsmul] at hy2
      rw [WithTop.coe_inj] at hy2
      rw [show (2 : ℕ) • z = 2 * z by rw [nsmul_eq_mul]; norm_num] at hy2
      rw [WithTop.coe_inj]
      omega

/-- The `x`-coordinate of the doubling map on a short Weierstrass curve. -/
def doubleX (A B x : K) : K :=
  (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) /
    (4 * x ^ 3 + 4 * A * x + 4 * B)

lemma val_div_neg
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0)
    (hx : v x = (z : WithTop ℤ)) :
    v (doubleX A B x) = (z : WithTop ℤ) := by
  have hnum := val_num_neg v hv2 hA hB hz hx
  have hdenv := val_den_neg v hv2 hA hB hz hx
  rw [doubleX, v.map_div, hnum, hdenv, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    WithTop.coe_inj]
  ring

/-- For a short Weierstrass curve, Mathlib's duplication formula is exactly
the quotient `doubleX`. -/
lemma addX_self_short
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    {x y : K} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) = doubleX W.a₄ W.a₆ x := by
  rw [W.addX_self_of_Y_ne h hn]
  dsimp [doubleX]
  simp only [b₂, b₄, b₆, b₈, h1, h2, h3]
  ring_nf

/-- Doubling preserves the negative valuation `-2r`. -/
lemma doubleX_val
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r) {x : K}
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    v (doubleX A B x) = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) :=
  val_div_short v hv2 hA hB hr hx

/-- Every iterated doubling preserves the negative valuation `-2r`. -/
lemma iterate_doubleX_val
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r) (x : K)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    ∀ m : ℕ, v ((doubleX A B)^[m] x)
      = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ) := by
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact doubleX_val v hv2 hA hB hr ih

/-- No iterated doubling of a point with `v x = -2r < 0` is zero. -/
lemma iterate_doubleX_ne_zero
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {r : ℕ} (hr : 0 < r) (x : K)
    (hx : v x = (((-(2 * (r : ℤ))) : ℤ) : WithTop ℤ)) :
    ∀ m : ℕ, (doubleX A B)^[m] x ≠ 0 := by
  intro m h0
  have hv := iterate_doubleX_val v hv2 hA hB hr x hx m
  rw [h0, v.map_zero] at hv
  exact WithTop.top_ne_coe hv

/-- A point with `v y = -3r` is nonzero. -/
lemma y_ne_zero_of_val
    (v : AddValuation K (WithTop ℤ)) {y : K} {r : ℕ}
    (hy : v y = (((-(3 * (r : ℤ))) : ℤ) : WithTop ℤ)) : y ≠ 0 := by
  intro h
  rw [h, v.map_zero] at hy
  exact WithTop.coe_ne_top hy.symm

/-- A point with `v y = -3r` is not its own negative (so doubling is not
the point at infinity, in characteristic different from two). -/
lemma y_ne_neg_self_of_val
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {y : K} {r : ℕ}
    (hy : v y = (((-(3 * (r : ℤ))) : ℤ) : WithTop ℤ)) : y ≠ -y := by
  intro h
  have h2 : (2 : K) * y = 0 := by
    have hh : y + y = 0 := by
      nth_rewrite 2 [h]
      ring
    simpa [two_mul] using hh
  have hv : v ((2 : K) * y) = v (0 : K) := congrArg v h2
  rw [v.map_mul, hv2, hy, zero_add, v.map_zero] at hv
  exact WithTop.coe_ne_top hv

lemma y_ne_negY_short
    [DecidableEq K] (W : Affine K) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B x y : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0)
    (hx : v x = (z : WithTop ℤ))
    (heq : y ^ 2 = x ^ 3 + A * x + B) :
    y ≠ W.negY x y := by
  intro hyneg
  have hneg : W.negY x y = -y := by
    rw [WeierstrassCurve.Affine.negY, h1, h3]
    ring
  have hy : y = -y := by
    rw [hneg] at hyneg
    exact hyneg
  have h2y : (2 : K) * y = 0 := by
    have hh : y + y = 0 := by
      nth_rewrite 2 [hy]
      ring
    simpa [two_mul] using hh
  have h2ne : (2 : K) ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hv2
    exact WithTop.top_ne_zero hv2
  have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2ne
  have hzeroeq : (0 : K) = x ^ 3 + A * x + B := by
    simpa [hy0] using heq
  have hrhs := val_rhs_neg v hA hB hz hx
  have hv := congrArg v hzeroeq
  rw [v.map_zero, hrhs] at hv
  exact WithTop.top_ne_coe hv

def xcoord (W : Affine K) : W.Point → K
  | .zero => 0
  | .some x _ _ => x

lemma xcoord_add_self_short
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    {x y : K} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    xcoord W (Point.some x y h + Point.some x y h) = doubleX W.a₄ W.a₆ x := by
  rw [Point.add_self_of_Y_ne hn]
  exact addX_self_short W h1 h2 h3 h.left hn

lemma xcoord_add_self_of_val_neg
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {z : ℤ} (hz : z < 0)
    (hx : v (xcoord W P) = (z : WithTop ℤ)) :
    xcoord W (P + P) = doubleX W.a₄ W.a₆ (xcoord W P) ∧
      v (xcoord W (P + P)) = (z : WithTop ℤ) := by
  cases P with
  | zero =>
      simp only [xcoord] at hx ⊢
      rw [v.map_zero] at hx
      exact (WithTop.top_ne_coe hx).elim
  | some x y hns =>
      have hx' : v x = (z : WithTop ℤ) := hx
      have heq : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
        have heq0 := hns.left
        rw [WeierstrassCurve.Affine.equation_iff, h1, h2, h3] at heq0
        simpa [mul_zero, zero_mul, add_zero, add_assoc] using heq0
      have hn : y ≠ W.negY x y :=
        y_ne_negY_short W h1 h3 v hv2 hA hB hz hx' heq
      have hrec := xcoord_add_self_short W h1 h2 h3 hns hn
      constructor
      · exact hrec
      · rw [hrec]
        exact val_div_neg v hv2 hA hB hz hx'

lemma iterate_add_self_xcoord_and_val
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {z : ℤ} (hz : z < 0)
    (hx : v (xcoord W P) = (z : WithTop ℤ)) :
    ∀ m : ℕ,
      xcoord W ((fun P => P + P)^[m] P) =
        (doubleX W.a₄ W.a₆)^[m] (xcoord W P) ∧
      v (xcoord W ((fun P => P + P)^[m] P)) = (z : WithTop ℤ) := by
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep := xcoord_add_self_of_val_neg W h1 h2 h3 v hv2 hA hB _ hz ih.2
      constructor
      · rw [hstep.1, ih.1]
      · exact hstep.2

lemma iterate_add_self_ne_zero
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {z : ℤ} (hz : z < 0)
    (hx : v (xcoord W P) = (z : WithTop ℤ)) :
    ∀ m : ℕ, (fun P => P + P)^[m] P ≠ 0 := by
  intro m h
  have hval := (iterate_add_self_xcoord_and_val W h1 h2 h3 v hv2 hA hB P hz hx m).2
  rw [h] at hval
  change v (0 : K) = (z : WithTop ℤ) at hval
  rw [v.map_zero] at hval
  exact WithTop.top_ne_coe hval

lemma pow_two_nsmul_eq_iterate_add_self
    [DecidableEq K] (W : Affine K) (P : W.Point) :
    ∀ m : ℕ, (2 ^ m : ℕ) • P = (fun Q => Q + Q)^[m] P := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', mul_nsmul', ih, two_nsmul, Function.iterate_succ_apply']

lemma pow_two_nsmul_ne_zero
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) {z : ℤ} (hz : z < 0)
    (hx : v (xcoord W P) = (z : WithTop ℤ)) :
    ∀ m : ℕ, (2 ^ m : ℕ) • P ≠ 0 := by
  intro m h
  rw [pow_two_nsmul_eq_iterate_add_self] at h
  exact iterate_add_self_ne_zero W h1 h2 h3 v hv2 hA hB P hz hx m h

lemma exists_int_lt_of_withTop_lt_zero {a : WithTop ℤ} (h : a < 0) :
    ∃ z : ℤ, z < 0 ∧ a = (z : WithTop ℤ) := by
  cases a with
  | top => exact (not_lt_of_ge le_top h).elim
  | coe z => exact ⟨z, by exact_mod_cast h, rfl⟩

def InReductionKernel [DecidableEq K] (W : Affine K)
    (v : AddValuation K (WithTop ℤ)) (P : W.Point) : Prop :=
  v (xcoord W P) < 0

theorem kernel_no_two_power_torsion
    [DecidableEq K] (W : Affine K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    (hA : (0 : WithTop ℤ) ≤ v W.a₄) (hB : (0 : WithTop ℤ) ≤ v W.a₆)
    (P : W.Point) (hP : InReductionKernel W v P) :
    ∀ m : ℕ, (2 ^ m : ℕ) • P ≠ 0 := by
  rcases exists_int_lt_of_withTop_lt_zero hP with ⟨z, hz, hx⟩
  exact pow_two_nsmul_ne_zero W h1 h2 h3 v hv2 hA hB P hz hx

lemma iterate_doubleX_val_neg
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0) (x : K)
    (hx : v x = (z : WithTop ℤ)) :
    ∀ m : ℕ, v ((doubleX A B)^[m] x) = (z : WithTop ℤ) := by
  intro m
  induction m with
  | zero => simpa using hx
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact val_div_neg v hv2 hA hB hz ih

lemma iterate_doubleX_ne_zero_neg
    (v : AddValuation K (WithTop ℤ)) (hv2 : v (2 : K) = 0)
    {A B : K} (hA : (0 : WithTop ℤ) ≤ v A) (hB : (0 : WithTop ℤ) ≤ v B)
    {z : ℤ} (hz : z < 0) (x : K)
    (hx : v x = (z : WithTop ℤ)) :
    ∀ m : ℕ, (doubleX A B)^[m] x ≠ 0 := by
  intro m h0
  have hv := iterate_doubleX_val_neg v hv2 hA hB hz x hx m
  rw [h0, v.map_zero] at hv
  exact WithTop.top_ne_coe hv

end EllipticCoverage.M2GoodRedTorsion
