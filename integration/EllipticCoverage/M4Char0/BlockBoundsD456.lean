-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import EllipticCoverage.M4Char0.BlockCountLemmas
public import EllipticCoverage.M4Bucket.ScaledBucket
public import Submission.Commons.NumberTheory.DivisorBound.card_divisors_le_rpow
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact D4/D5/D6 single-block bounds (characteristic zero)

This file proves the four exact single-block counting theorems for the characteristic-zero
coverage argument, for the scaled short Weierstrass curve `y^2 = x^3 + A u^4 x + B u^6`.
-/

open Finset
open scoped BigOperators Classical

namespace EllipticCoverage.M4Char0

open EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- **Target 1.**  A rational root of a monic cubic with integer coefficients is an integer.

Multiplying `q^3 + a q + b = 0` by `q.den^3` gives
`q.num^3 + a q.num q.den^2 + b q.den^3 = 0`, so `q.den ∣ q.num^3`.  Since
`q.num.natAbs` is coprime to `q.den`, this forces `q.den ∣ 1`, hence `q.den = 1`. -/
lemma rat_root_monic_cubic_isInt (a b : ℤ) (q : ℚ)
    (hroot : q ^ 3 + (a : ℚ) * q + (b : ℚ) = 0) :
    ∃ t : ℤ, q = (t : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hmain : (q.num : ℚ) ^ 3 + (a : ℚ) * (q.num : ℚ) * (q.den : ℚ) ^ 2 +
      (b : ℚ) * (q.den : ℚ) ^ 3 = 0 := by
    have h := hroot
    rw [← Rat.num_div_den q] at h
    field_simp at h
    linear_combination h
  have hint : q.num ^ 3 + a * q.num * (q.den : ℤ) ^ 2 + b * (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hmain
  have hdvd2 : (q.den : ℤ) ^ 2 ∣ q.num ^ 3 := by
    refine ⟨-(a * q.num + b * (q.den : ℤ)), ?_⟩
    linear_combination hint
  have hdvd : (q.den : ℤ) ∣ q.num ^ 3 :=
    dvd_trans (by exact ⟨(q.den : ℤ), by ring⟩) hdvd2
  have hdvdNat : q.den ∣ q.num.natAbs ^ 3 := by
    have h := (Int.natAbs_dvd_natAbs).mpr hdvd
    simpa using h
  have hcop : Nat.Coprime (q.num.natAbs ^ 3) q.den := q.reduced.pow_left 3
  have hden1 : q.den = 1 := by
    have h : q.den ∣ 1 := (hcop.symm).dvd_of_dvd_mul_left (by simpa using hdvdNat)
    exact Nat.dvd_one.mp h
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden1]
  norm_num

end EllipticCoverage.M4Char0

namespace EllipticCoverage.M4Char0

open EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

section RootBound

/-- Real root bound for a monic cubic: any real root `t` of `t^3 + a t + b` satisfies
`|t| ≤ 1 + sqrt |a| + |b|^(1/3)`. -/
lemma real_cubic_root_abs_le (a b t : ℝ) (hroot : t ^ 3 + a * t + b = 0) :
    |t| ≤ 1 + Real.sqrt |a| + |b| ^ ((1 : ℝ) / 3) := by
  set c : ℝ := |b| ^ ((1 : ℝ) / 3) with hc
  have hc_nonneg : 0 ≤ c := by rw [hc]; positivity
  have hc_cube : c ^ 3 = |b| := by
    have h1 : c ^ 3 = c ^ (3 : ℝ) := (Real.rpow_natCast c 3).symm
    rw [h1, hc, ← Real.rpow_mul (abs_nonneg b) (1 / 3) 3]
    norm_num
  have htri : |t| ^ 3 ≤ |a| * |t| + |b| := by
    have ht3 : t ^ 3 = -(a * t + b) := by linear_combination hroot
    calc |t| ^ 3 = |t ^ 3| := by rw [abs_pow]
      _ = |-(a * t + b)| := by rw [ht3]
      _ = |a * t + b| := by rw [abs_neg]
      _ ≤ |a * t| + |b| := abs_add_le _ _
      _ = |a| * |t| + |b| := by rw [abs_mul]
  by_cases h : |t| ≤ 1 + Real.sqrt |a| + c
  · exact h
  push Not at h
  set u : ℝ := |t| with hu_def
  have hu : 0 < u := by rw [hu_def]; linarith [h, Real.sqrt_nonneg |a|, hc_nonneg]
  have htriu : u ^ 3 ≤ |a| * u + |b| := by rw [hu_def]; exact htri
  have hu2 : u ^ 2 ≤ |a| + |b| / u := by
    have h1 : u ^ 2 - |a| ≤ |b| / u := by
      rw [le_div_iff₀ hu]
      nlinarith [htriu]
    linarith
  have hcu : c ≤ u := by rw [hu_def]; linarith [h, Real.sqrt_nonneg |a|]
  have hbu : |b| / u ≤ c ^ 2 := by
    rcases lt_or_eq_of_le hc_nonneg with hcpos | hc0
    · calc |b| / u = c ^ 3 / u := by rw [hc_cube]
        _ = c ^ 2 * (c / u) := by field_simp
        _ ≤ c ^ 2 * 1 := by
          gcongr
          rw [div_le_one hu]
          exact hcu
        _ = c ^ 2 := by ring
    · have hc0' : c = 0 := hc0.symm
      have hb0 : |b| = 0 := by rw [← hc_cube, hc0']; ring
      rw [hb0, hc0']; simp
  have hu2' : u ^ 2 ≤ |a| + c ^ 2 := le_trans hu2 (by linarith)
  have hle : u ≤ Real.sqrt |a| + c := by
    have hcross : |a| + c ^ 2 ≤ (Real.sqrt |a| + c) ^ 2 := by
      have hsa : Real.sqrt |a| ^ 2 = |a| := Real.sq_sqrt (abs_nonneg a)
      nlinarith [hsa, mul_nonneg hc_nonneg (Real.sqrt_nonneg |a|)]
    have hsq : u ^ 2 ≤ (Real.sqrt |a| + c) ^ 2 := le_trans hu2' hcross
    have h1 := sq_le_sq.mp hsq
    rwa [abs_of_pos hu,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hc_nonneg)] at h1
  rw [hu_def] at hle
  linarith [h, hle]


/-- Scaled root bound: for the curve `y² = x³ + A u⁴ x + B u⁶` with `1 ≤ u`, any integer
root `t` of the cubic satisfies `|t| ≤ (1 + sqrt|A| + |B|^(1/3)) * u²`. -/
lemma scaled_cubic_root_abs_le (A B u t : ℤ) (hu : 1 ≤ u)
    (hroot : t ^ 3 + A * u ^ 4 * t + B * u ^ 6 = 0) :
    |(t : ℝ)| ≤ (1 + Real.sqrt |(A : ℝ)| + |(B : ℝ)| ^ ((1 : ℝ) / 3)) * (u : ℝ) ^ 2 := by
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := by linarith
  have hrootR : ((t : ℝ)) ^ 3 + ((A * u ^ 4 : ℤ) : ℝ) * (t : ℝ) +
      ((B * u ^ 6 : ℤ) : ℝ) = 0 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hroot
    push_cast at h
    have e1 : ((A * u ^ 4 : ℤ) : ℝ) = (A : ℝ) * (u : ℝ) ^ 4 := by push_cast; ring
    have e2 : ((B * u ^ 6 : ℤ) : ℝ) = (B : ℝ) * (u : ℝ) ^ 6 := by push_cast; ring
    rw [e1, e2]
    linear_combination h
  have h := real_cubic_root_abs_le ((A * u ^ 4 : ℤ) : ℝ) ((B * u ^ 6 : ℤ) : ℝ) (t : ℝ) hrootR
  have hcast_a : ((A * u ^ 4 : ℤ) : ℝ) = (A : ℝ) * (u : ℝ) ^ 4 := by push_cast; ring
  have hcast_b : ((B * u ^ 6 : ℤ) : ℝ) = (B : ℝ) * (u : ℝ) ^ 6 := by push_cast; ring
  have hsq : Real.sqrt |((A * u ^ 4 : ℤ) : ℝ)| = Real.sqrt |(A : ℝ)| * (u : ℝ) ^ 2 := by
    rw [hcast_a, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4),
      Real.sqrt_mul (abs_nonneg (A : ℝ))]
    have h4 : Real.sqrt ((u : ℝ) ^ 4) = (u : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
    rw [h4]
  have hrp : |((B * u ^ 6 : ℤ) : ℝ)| ^ ((1 : ℝ) / 3) =
      |(B : ℝ)| ^ ((1 : ℝ) / 3) * (u : ℝ) ^ 2 := by
    rw [hcast_b, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6),
      Real.mul_rpow (abs_nonneg (B : ℝ)) (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)]
    have h6 : ((u : ℝ) ^ 6) ^ ((1 : ℝ) / 3) = (u : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (u : ℝ) 6, ← Real.rpow_mul hu0]
      norm_num
    rw [h6]
  rw [hsq, hrp] at h
  have hu2 : (1 : ℝ) ≤ (u : ℝ) ^ 2 := one_le_pow₀ huR
  nlinarith [h, hu2]

/-- Bound on the integer `3 t² + A u⁴` for a root `t` of the scaled cubic. -/
lemma three_t_sq_add_abs_le (A B u t : ℤ) (hu : 1 ≤ u)
    (hroot : t ^ 3 + A * u ^ 4 * t + B * u ^ 6 = 0) :
    |((3 * t ^ 2 + A * u ^ 4 : ℤ) : ℝ)| ≤
      (3 * (1 + Real.sqrt |(A : ℝ)| + |(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ 2 + |(A : ℝ)|) *
        (u : ℝ) ^ 4 := by
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := by linarith
  have ht := scaled_cubic_root_abs_le A B u t hu hroot
  have ht0 : (0 : ℝ) ≤ |(t : ℝ)| := abs_nonneg _
  have ht2 : |(t : ℝ)| ^ 2 ≤
      ((1 + Real.sqrt |(A : ℝ)| + |(B : ℝ)| ^ ((1 : ℝ) / 3)) * (u : ℝ) ^ 2) ^ 2 := by
    have hm := mul_self_le_mul_self ht0 ht
    simpa [pow_two] using hm
  have hcast : ((3 * t ^ 2 + A * u ^ 4 : ℤ) : ℝ) = 3 * (t : ℝ) ^ 2 + (A : ℝ) * (u : ℝ) ^ 4 := by
    push_cast; ring
  rw [hcast]
  calc |3 * (t : ℝ) ^ 2 + (A : ℝ) * (u : ℝ) ^ 4|
      ≤ 3 * (t : ℝ) ^ 2 + |(A : ℝ)| * (u : ℝ) ^ 4 := by
        calc |3 * (t : ℝ) ^ 2 + (A : ℝ) * (u : ℝ) ^ 4|
            ≤ |3 * (t : ℝ) ^ 2| + |(A : ℝ) * (u : ℝ) ^ 4| := abs_add_le _ _
          _ = 3 * (t : ℝ) ^ 2 + |(A : ℝ)| * (u : ℝ) ^ 4 := by
              rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (t : ℝ) ^ 2), abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)]
    _ = 3 * |(t : ℝ)| ^ 2 + |(A : ℝ)| * (u : ℝ) ^ 4 := by rw [sq_abs]
    _ ≤ 3 * ((1 + Real.sqrt |(A : ℝ)| + |(B : ℝ)| ^ ((1 : ℝ) / 3)) * (u : ℝ) ^ 2) ^ 2 +
          |(A : ℝ)| * (u : ℝ) ^ 4 := by
          nlinarith [ht2]
    _ = (3 * (1 + Real.sqrt |(A : ℝ)| + |(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ 2 + |(A : ℝ)|) *
          (u : ℝ) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
/-- **Target 2 (aux).**  If `P₁, P₂` on `E(a,b)` have integer abscissae `x₁, x₂` and their
ordinates `y₁, y₂` lie in the same quadratic squareclass `s · ℚ` (with `s^2 = d : ℤ`), and
`P₁ + P₂ = (t,0)` is a nonzero two-torsion point, then `t` is an integer. -/
lemma twoTorsion_xCoord_isInt_of_sameSquareclass (a b : ℤ)
    (x₁ x₂ : ℤ) (y₁ y₂ t : Qbar)
    (h₁ : (CharZeroCurve a b).Nonsingular (x₁ : Qbar) y₁)
    (h₂ : (CharZeroCurve a b).Nonsingular (x₂ : Qbar) y₂)
    (hT : (CharZeroCurve a b).Nonsingular t 0)
    (hsum : WeierstrassCurve.Affine.Point.some (x₁ : Qbar) y₁ h₁ +
            WeierstrassCurve.Affine.Point.some (x₂ : Qbar) y₂ h₂ =
            WeierstrassCurve.Affine.Point.some t 0 hT)
    (d : ℤ) (s : Qbar) (hs : s ^ 2 = (d : Qbar))
    (r₁ r₂ : ℚ) (hy₁ : y₁ = s * (r₁ : Qbar)) (hy₂ : y₂ = s * (r₂ : Qbar)) :
    ∃ t_int : ℤ, t = (t_int : Qbar) := by
  classical
  set W : WeierstrassCurve.Affine Qbar := CharZeroCurve a b with hW
  have hxy : ¬((x₁ : Qbar) = (x₂ : Qbar) ∧ y₁ = W.negY (x₂ : Qbar) y₂) := by
    rintro ⟨hx, hy⟩
    have hzero : WeierstrassCurve.Affine.Point.some (x₁ : Qbar) y₁ h₁ +
        WeierstrassCurve.Affine.Point.some (x₂ : Qbar) y₂ h₂ = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy
    rw [hsum] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hT hzero
  have hsum' := hsum
  rw [WeierstrassCurve.Affine.Point.add_some hxy] at hsum'
  have hx3 : W.addX (x₁ : Qbar) (x₂ : Qbar) (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) = t := by
    injection hsum' with hx _
  have haddX : W.addX (x₁ : Qbar) (x₂ : Qbar) (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂)
      = (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) ^ 2 - (x₁ : Qbar) - (x₂ : Qbar) := by
    simp [W, shortWeierstrass, WeierstrassCurve.Affine.addX]
  have hz : t = (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) ^ 2 - (x₁ : Qbar) - (x₂ : Qbar) := by
    rw [← hx3]
    exact haddX
  have hslope_sq : ∃ q : ℚ,
      (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) ^ 2 = (d : Qbar) * (q : Qbar) ^ 2 := by
    by_cases hx : (x₁ : Qbar) = (x₂ : Qbar)
    · have hxZ : x₁ = x₂ := by exact_mod_cast hx
      have hYne : y₁ ≠ W.negY (x₂ : Qbar) y₂ := fun hy => hxy ⟨hx, hy⟩
      have hyeq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hYne
      subst x₂
      rw [← hyeq] at h₂ hYne hz ⊢
      have hYne' : y₁ ≠ W.negY (x₁ : Qbar) y₁ := hYne
      have hy0 : y₁ ≠ 0 := by
        intro h0
        apply hYne'
        simp [W, shortWeierstrass, WeierstrassCurve.Affine.negY, h0]
      have hs0 : s ≠ 0 := by
        intro hs0
        apply hy0
        rw [hy₁, hs0]
        ring
      have hr0 : r₁ ≠ 0 := by
        intro hr0
        apply hy0
        rw [hy₁, hr0]
        ring
      have hd0 : d ≠ 0 := by
        intro hd0
        apply hs0
        have h : s ^ 2 = 0 := by rw [hs, hd0]; norm_num
        exact (mul_self_eq_zero).mp (by simpa [pow_two] using h)
      have hslope : W.slope (x₁ : Qbar) (x₁ : Qbar) y₁ y₁ =
          (3 * (x₁ : Qbar) ^ 2 + (a : Qbar)) / (2 * y₁) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne']
        simp [W, shortWeierstrass, WeierstrassCurve.Affine.negY]
        ring
      refine ⟨(3 * (x₁ : ℚ) ^ 2 + (a : ℚ)) / (2 * (d : ℚ) * r₁), ?_⟩
      have hsl : W.slope (x₁ : Qbar) (x₁ : Qbar) y₁ y₁ =
          s * (((3 * (x₁ : ℚ) ^ 2 + (a : ℚ)) / (2 * (d : ℚ) * r₁) : ℚ) : Qbar) := by
        rw [hslope, hy₁]
        have hcast : (((3 * (x₁ : ℚ) ^ 2 + (a : ℚ)) / (2 * (d : ℚ) * r₁) : ℚ) : Qbar)
            = (3 * (x₁ : Qbar) ^ 2 + (a : Qbar)) / (2 * (d : Qbar) * (r₁ : Qbar)) := by
          push_cast
          ring
        rw [hcast, show (d : Qbar) = s ^ 2 from hs.symm]
        field_simp [hs0, hr0]
      rw [hsl, mul_pow, hs]
    · have hxQ : (x₁ : Qbar) ≠ (x₂ : Qbar) := hx
      have hslope : W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂ =
          (y₁ - y₂) / ((x₁ : Qbar) - (x₂ : Qbar)) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ]
      refine ⟨(r₁ - r₂) / ((x₁ : ℚ) - (x₂ : ℚ)), ?_⟩
      have hsl : W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂ =
          s * (((r₁ - r₂) / ((x₁ : ℚ) - (x₂ : ℚ)) : ℚ) : Qbar) := by
        rw [hslope, hy₁, hy₂]
        have hcast : (((r₁ - r₂) / ((x₁ : ℚ) - (x₂ : ℚ)) : ℚ) : Qbar)
            = ((r₁ : Qbar) - (r₂ : Qbar)) / ((x₁ : Qbar) - (x₂ : Qbar)) := by
          push_cast
          ring
        rw [hcast]
        have hxden : (x₁ : Qbar) - (x₂ : Qbar) ≠ 0 := sub_ne_zero.mpr hxQ
        field_simp
      rw [hsl, mul_pow, hs]
  obtain ⟨q, hq⟩ := hslope_sq
  set qt : ℚ := d * q ^ 2 - (x₁ : ℚ) - (x₂ : ℚ) with hqt
  have ht_eq : t = (qt : Qbar) := by
    rw [hz, hq]
    rw [hqt]
    push_cast
    ring
  have hTeq : (0 : Qbar) ^ 2 = t ^ 3 + (a : Qbar) * t + (b : Qbar) :=
    (shortWeierstrass_equation (a : Qbar) (b : Qbar) t 0).mp (by simpa [W, CharZeroCurve] using hT.1)
  have hrootQbar : (qt : Qbar) ^ 3 + (a : Qbar) * (qt : Qbar) + (b : Qbar) = 0 := by
    have h := hTeq
    rw [ht_eq] at h
    norm_num at h
    linear_combination -h
  have hrootQ : qt ^ 3 + (a : ℚ) * qt + (b : ℚ) = 0 := by
    apply Rat.cast_injective (α := Qbar)
    push_cast
    exact hrootQbar
  obtain ⟨t_int, ht_int⟩ := rat_root_monic_cubic_isInt a b qt hrootQ
  refine ⟨t_int, ?_⟩
  rw [ht_eq, ht_int]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
/-- **D4: two-torsion pair block bound.** For the scaled curve `y² = x³ + A u⁴ x + B u⁶`
with `u² ≤ X`, the number of pairs `(x₁,x₂) ∈ [1,X]²` which are abscissae of points summing
to a fixed rational 2-torsion point is `O(X^(1 - 1/48))`. -/
theorem card_pair_block_twoTorsion_le (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u X : ℕ) (t_int : ℤ), 1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
      (hT : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (t_int : Qbar) 0) →
      ((((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter fun p =>
          ∃ (y₁ y₂ : Qbar)
            (h₁ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.1 : Qbar) y₁)
            (h₂ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.2 : Qbar) y₂),
            WeierstrassCurve.Affine.Point.some (p.1 : Qbar) y₁ h₁ +
            WeierstrassCurve.Affine.Point.some (p.2 : Qbar) y₂ h₂ =
            WeierstrassCurve.Affine.Point.some (t_int : Qbar) 0 hT).card : ℝ) ≤
        C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
  obtain ⟨Cτ, hCτpos, hCτ⟩ :=
    Commons.NumberTheory.DivisorBound.card_divisors_le_rpow (1 / 4) (by norm_num)
  let K : ℝ := 1 + Real.sqrt |(A : ℝ)| + |(B : ℝ)| ^ ((1 : ℝ) / 3)
  let N : ℝ := 3 * K ^ 2 + |(A : ℝ)|
  let C : ℝ := 2 * Cτ * N ^ ((1 : ℝ) / 4)
  have hK1 : 1 ≤ K := by
    have h1 := Real.sqrt_nonneg |(A : ℝ)|
    have h2 := Real.rpow_nonneg (abs_nonneg (B : ℝ)) ((1 : ℝ) / 3)
    simp only [K]; linarith
  have hKpos : 0 < K := by linarith
  have hNpos : 0 < N := by
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    have hA0 : (0 : ℝ) ≤ |(A : ℝ)| := abs_nonneg _
    have : (3 : ℝ) ≤ N := by simp only [N]; nlinarith
    linarith
  have hCpos : 0 < C := by
    have h2 : (0 : ℝ) < 2 * Cτ := by positivity
    have h4 : 0 < N ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hNpos _
    simp only [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro u X t_int hu hX huX hT
  set a : ℤ := A * (u : ℤ) ^ 4 with ha
  set b : ℤ := B * (u : ℤ) ^ 6 with hb
  have hrootQ : (t_int : Qbar) ^ 3 + (a : Qbar) * (t_int : Qbar) + (b : Qbar) = 0 := by
    have h := (shortWeierstrass_equation (a : Qbar) (b : Qbar) (t_int : Qbar) 0).mp
      (by simpa [CharZeroCurve] using hT.1)
    norm_num at h
    linear_combination -h
  have hroot : t_int ^ 3 + a * t_int + b = 0 := by
    apply Int.cast_injective (α := Qbar)
    push_cast
    exact hrootQ
  have hroot_lit : t_int ^ 3 + A * (u : ℤ) ^ 4 * t_int + B * (u : ℤ) ^ 6 = 0 := by
    rw [← ha, ← hb]
    exact hroot
  have hns : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    intro h
    apply hΔ
    have key : 4 * a ^ 3 + 27 * b ^ 2 = (u : ℤ) ^ 12 * (4 * A ^ 3 + 27 * B ^ 2) := by
      rw [ha, hb]; ring
    rw [key] at h
    have hu12 : (u : ℤ) ^ 12 ≠ 0 := pow_ne_zero 12 (by omega : (u : ℤ) ≠ 0)
    exact (mul_eq_zero.mp h).resolve_left hu12
  have hd : 3 * t_int ^ 2 + a ≠ 0 := by
    intro h0
    apply hns
    have hb' : b = -(t_int ^ 3 + a * t_int) := by linear_combination hroot
    have hD : 4 * a ^ 3 + 27 * b ^ 2 = (3 * t_int ^ 2 + a) ^ 2 * (4 * a + 3 * t_int ^ 2) := by
      rw [hb']; ring
    rw [h0] at hD
    simpa using hD
  let F : Finset (ℤ × ℤ) :=
    (((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter fun p =>
      ∃ (y₁ y₂ : Qbar)
        (h₁ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.1 : Qbar) y₁)
        (h₂ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.2 : Qbar) y₂),
        WeierstrassCurve.Affine.Point.some (p.1 : Qbar) y₁ h₁ +
        WeierstrassCurve.Affine.Point.some (p.2 : Qbar) y₂ h₂ =
        WeierstrassCurve.Affine.Point.some (t_int : Qbar) 0 hT)
  change (F.card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48)
  have hle : F.card ≤ (Int.divisorsAntidiag (3 * t_int ^ 2 + a)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1 - t_int, p.2 - t_int))
    · intro p hp
      rw [Finset.mem_coe] at hp
      simp only [F, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, y₁, y₂, h₁, h₂, hsum⟩ := hp
      have hch := twoTorsion_chord ((A * (u : ℤ) ^ 4 : ℤ) : Qbar) ((B * (u : ℤ) ^ 6 : ℤ) : Qbar)
        (t_int : Qbar) (p.1 : Qbar) y₁ (p.2 : Qbar) y₂ hT h₁ h₂ hsum
      have hchZ : (p.1 - t_int) * (p.2 - t_int) = 3 * t_int ^ 2 + a := by
        rw [ha]
        apply Int.cast_injective (α := Qbar)
        push_cast
        push_cast at hch
        linear_combination hch
      exact (Int.prodMk_mem_divisorsAntidiag hd).mpr hchZ
    · intro p hp q hq hpq
      have h1 : p.1 - t_int = q.1 - t_int := congrArg Prod.fst hpq
      have h2 : p.2 - t_int = q.2 - t_int := congrArg Prod.snd hpq
      ext
      · exact sub_left_injective h1
      · exact sub_left_injective h2
  have hn_bound : (((3 * t_int ^ 2 + a).natAbs : ℝ)) ≤ N * (X : ℝ) ^ 2 := by
    have ht := three_t_sq_add_abs_le A B (u : ℤ) t_int (by exact_mod_cast hu) hroot_lit
    have huX2 : (u : ℝ) ^ 4 ≤ (X : ℝ) ^ 2 := by
      have huR : ((u : ℝ)) ^ 2 ≤ (X : ℝ) := by exact_mod_cast huX
      have h4 : (((u : ℝ)) ^ 2) ^ 2 ≤ ((X : ℝ)) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) huR 2
      calc (u : ℝ) ^ 4 = ((u : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (X : ℝ) ^ 2 := h4
    have hcast : (((3 * t_int ^ 2 + a).natAbs : ℝ)) = |((3 * t_int ^ 2 + a : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hcast, ha]
    calc |((3 * t_int ^ 2 + A * (u : ℤ) ^ 4 : ℤ) : ℝ)| ≤ N * (u : ℝ) ^ 4 := by
          simpa only [K, N, Int.cast_natCast] using ht
      _ ≤ N * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_left huX2 (le_of_lt hNpos)
  have hn_pow : (((3 * t_int ^ 2 + a).natAbs : ℝ)) ^ ((1 : ℝ) / 4) ≤
      N ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    have hle' : (((3 * t_int ^ 2 + a).natAbs : ℝ)) ^ ((1 : ℝ) / 4) ≤
        (N * (X : ℝ) ^ 2) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hn_bound (by norm_num)
    have hmul : (N * (X : ℝ) ^ 2) ^ ((1 : ℝ) / 4) =
        N ^ ((1 : ℝ) / 4) * ((X : ℝ) ^ 2) ^ ((1 : ℝ) / 4) :=
      Real.mul_rpow (le_of_lt hNpos) (by positivity)
    have hXsq : ((X : ℝ) ^ 2) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (X : ℝ))]
      norm_num
    calc _ ≤ (N * (X : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := hle'
      _ = N ^ ((1 : ℝ) / 4) * ((X : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := hmul
      _ = N ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hXsq]
  have hXpow : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
    have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    exact Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
  have hcard_da := EllipticCoverage.M1TwoTorsionSemaev.Int.card_divisorsAntidiag (3 * t_int ^ 2 + a)
  have h1 : (F.card : ℝ) ≤ 2 * (((3 * t_int ^ 2 + a).natAbs.divisors.card : ℝ)) := by
    exact_mod_cast (show F.card ≤ 2 * (3 * t_int ^ 2 + a).natAbs.divisors.card from by
      rw [← hcard_da]; exact hle)
  have h2 : 2 * (((3 * t_int ^ 2 + a).natAbs.divisors.card : ℝ)) ≤
      2 * (Cτ * (((3 * t_int ^ 2 + a).natAbs : ℝ)) ^ ((1 : ℝ) / 4)) := by
    exact mul_le_mul_of_nonneg_left (hCτ (3 * t_int ^ 2 + a).natAbs)
      (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : 2 * (Cτ * (((3 * t_int ^ 2 + a).natAbs : ℝ)) ^ ((1 : ℝ) / 4)) ≤
      2 * (Cτ * (N ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2))) := by
    have hc2 : (0 : ℝ) ≤ 2 * Cτ := by positivity
    have hm := mul_le_mul_of_nonneg_left hn_pow hc2
    nlinarith [hm]
  have h4 : 2 * (Cτ * (N ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2))) ≤
      C * (X : ℝ) ^ ((1 : ℝ) - 1 / 48) := by
    have hCdef : C = 2 * Cτ * N ^ ((1 : ℝ) / 4) := rfl
    have hCnonneg : (0 : ℝ) ≤ C := le_of_lt hCpos
    have heq : 2 * (Cτ * (N ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2))) =
        C * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hCdef]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hXpow hCnonneg
  linarith [h1, h2, h3, h4]

end RootBound
