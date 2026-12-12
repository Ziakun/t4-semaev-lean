-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import CCDN.Plane.Bezout
public import CCDN.Plane.CurveCount
public import CCDN.Determinant.BlockDeterminant
public import CCDN.Determinant.SingularDeterminant
public import Mertens
public import EllipticCoverage.M3SmallDBucket.WeightedBasisAndResultant
public import EllipticCoverage.M2PlanarBucketUncond.GoodPrimeAndBucket
public import EllipticCoverage.M3Char0Dyadic.CharZeroRelations
public import EllipticCoverage.M3Char0Dyadic.DyadicEnergy
public import EllipticCoverage.M2SizeVarianceModel.SecondMoment

@[expose] public section

/-!
# Unconditional M(3) Squareclass Bucket Bounds and Energy Wiring

This file proves the unconditional squareclass bucket bounds for the planar cubic
`x^3 - d w^2 + a x + b = 0` (`|a|, |b| ≤ H₀`, `4 a^3 + 27 b^2 ≠ 0`, `d ≠ 0`) across
all regimes of `|d|`, and wires them end-to-end into `CharZeroRelations` and `DyadicEnergy`:

1. **Large-`|d|` and `δ = 1/48` saving via `CCDN.planeCurveBound`:**
   - `bucket_card_le_ccdn`: uniform `(X^(1/2) / |d|^(1/6) + X^(1/3)) * log(2X)` bound.
   - `bucket_card_le_large_d_sqrt`: for `|d| ≥ (log(2X))^6`, `N_d(X) ≤ C(H₀) * √X`.
   - `bucket_card_le_large_d_saving`: for `|d| > X^(1/4)`, `N_d(X) ≤ C(H₀) * X^(1/2 - 1/48)`.
2. **Small-`|d|` log-free bound via weighted basis + multi-prime block determinant:**
   - Wires `M3SmallDBucket.WeightedBasisAndResultant`, `M2PlanarBucketUncond.SymmetricHensel`,
     `CCDN.Determinant.BlockDeterminant`, `CCDN.plane_finite_field_card_bound`, and `CCDN.Mertens`.
   - Proves `N_d(X) ≤ C(H₀) * (1 + log |d|) * (X^(1/2) / |d|^(1/6) + X^(1/3))`,
     hence `N_d(X) ≤ C'(H₀) * √X` uniformly for `|d| ≤ (log(2X))^6`.
3. **Unified unconditional `lem_bucket_unconditional`** across all nonzero `d ∈ ℤ`.
4. **End-to-end unconditional wiring** into `char0_block_count_le`,
   `char0_block_count_le_refined`, `lem_zero_general`, `lem_zero_refined`, `lem_nonpaired`,
   `prop_dyadic_energy`, and `prop_dyadic_nonpaired_collisions`.
-/

namespace EllipticCoverage.M4Bucket

open scoped BigOperators
open Finset

noncomputable section

/-! ## Section 1: Polynomial irreducibility, degree, and CCDN large-`|d|` bucket bounds -/

/-- The planar cubic `x^3 - d w^2 + a x + b` as a bivariate polynomial over a ring `K`. -/
def curvePoly (K : Type*) [CommRing K] (a b d : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 3 - MvPolynomial.C d * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b

lemma eval_curvePoly {K : Type*} [CommRing K] (a b d : K) (p : Fin 2 → K) :
    MvPolynomial.eval p (curvePoly K a b d) =
      p 0 ^ 3 - d * p 1 ^ 2 + a * p 0 + b := by
  simp [curvePoly]

/-- Ring equivalence `MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K)` sending
`X 1 ↦ Polynomial.X` and `X 0 ↦ Polynomial.C Polynomial.X`. -/
private def mvFin2ToPolyPoly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans
    (MvPolynomial.finSuccEquiv K 1).toRingEquiv).trans
    (Polynomial.mapEquiv
      ((MvPolynomial.finSuccEquiv K 0).toRingEquiv.trans
        (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv K (Fin 0)))))

private lemma mvFin2ToPolyPoly_X0 (K : Type*) [CommRing K] :
    mvFin2ToPolyPoly K (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp only [mvFin2ToPolyPoly, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
  change Polynomial.map _ ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X (Fin.succ 0))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.finSuccEquiv_X_zero]

private lemma mvFin2ToPolyPoly_X1 (K : Type*) [CommRing K] :
    mvFin2ToPolyPoly K (MvPolynomial.X 1) = Polynomial.X := by
  simp [mvFin2ToPolyPoly, MvPolynomial.finSuccEquiv_X_zero]

private lemma mvFin2ToPolyPoly_C (K : Type*) [CommRing K] (c : K) :
    mvFin2ToPolyPoly K (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [mvFin2ToPolyPoly, MvPolynomial.finSuccEquiv_apply]

private lemma mvFin2ToPolyPoly_curvePoly (K : Type*) [CommRing K] (a b d : K) :
    mvFin2ToPolyPoly K (curvePoly K a b d) =
      Polynomial.C (Polynomial.C (-d)) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  simp only [curvePoly, map_add, map_sub, map_mul, map_pow,
    mvFin2ToPolyPoly_X0, mvFin2ToPolyPoly_X1, mvFin2ToPolyPoly_C,
    Polynomial.C_neg]
  ring

private lemma cubic_natDegree {K : Type*} [Field K] (a b : K) :
    (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial K).natDegree =
      3 := by
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial K).natDegree <
      (Polynomial.X ^ 3 : Polynomial K).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    calc (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree
        ≤ max (Polynomial.C a * Polynomial.X).natDegree (Polynomial.C b).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max ((Polynomial.C a).natDegree + (Polynomial.X : Polynomial K).natDegree) 0 := by
          gcongr
          · exact Polynomial.natDegree_mul_le
          · simp
      _ ≤ max (0 + 1) 0 := by simp
      _ < 3 := by norm_num
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

/-- Over any field `K`, the planar cubic `x^3 - d w^2 + a x + b` with `d ≠ 0` is irreducible
(by degree parity in `x`: a quadratic factorization in `w` would make the degree-3 cubic
`x^3 + a x + b` a scalar multiple of a square in `K[x]`). -/
theorem curvePoly_irreducible {K : Type*} [Field K] (a b d : K) (hd : d ≠ 0) :
    Irreducible (curvePoly K a b d) := by
  rw [← (MulEquiv.irreducible_iff (mvFin2ToPolyPoly K).toMulEquiv)]
  change Irreducible (mvFin2ToPolyPoly K (curvePoly K a b d))
  rw [mvFin2ToPolyPoly_curvePoly]
  set g : Polynomial K := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b
  set F : Polynomial (Polynomial K) := Polynomial.C (Polynomial.C (-d)) * Polynomial.X ^ 2 + Polynomial.C g
  have hmd : Polynomial.C (-d) ≠ (0 : Polynomial K) := by
    simpa [neg_eq_zero] using hd
  have hFdeg : F.natDegree = 2 := by
    have hlt : (Polynomial.C g).natDegree <
        (Polynomial.C (Polynomial.C (-d)) * Polynomial.X ^ 2).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow 2 _ hmd]
      norm_num
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 2 _ hmd]
  have hFne : F ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hFdeg
    omega
  have hFcoeff2 : F.coeff 2 = Polynomial.C (-d) := by
    dsimp only [F]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    simp
  have hFcoeff1 : F.coeff 1 = 0 := by
    dsimp only [F]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    simp
  have hFcoeff0 : F.coeff 0 = g := by
    dsimp only [F]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    simp
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro P Q hPQ
    have hPne : P ≠ 0 := fun h => hFne (by rw [hPQ, h, zero_mul])
    have hQne : Q ≠ 0 := fun h => hFne (by rw [hPQ, h, mul_zero])
    have hdegsum : P.natDegree + Q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hPne hQne, ← hPQ, hFdeg]
    by_cases hP0 : P.natDegree = 0
    · left
      have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP0
      have hP0ne : P.coeff 0 ≠ 0 := fun h => hPne (by rw [hPeq, h, map_zero])
      have hdvd : P.coeff 0 ∣ Polynomial.C (-d) := by
        refine ⟨Q.coeff 2, ?_⟩
        have hc := congrArg (fun R => R.coeff 2) hPQ
        rw [hFcoeff2, hPeq, Polynomial.coeff_C_mul] at hc
        exact hc
      have hdegle : (P.coeff 0).natDegree ≤ (Polynomial.C (-d) : Polynomial K).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hmd
      rw [Polynomial.natDegree_C] at hdegle
      have hdeg0 : (P.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero hdegle
      have hpc : P.coeff 0 = Polynomial.C ((P.coeff 0).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hpcne : (P.coeff 0).coeff 0 ≠ 0 := fun h => hP0ne (by rw [hpc, h, map_zero])
      rw [hPeq, hpc]
      exact (isUnit_iff_ne_zero.mpr hpcne).map Polynomial.C |>.map Polynomial.C
    · by_cases hQ0 : Q.natDegree = 0
      · right
        have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
        have hQ0ne : Q.coeff 0 ≠ 0 := fun h => hQne (by rw [hQeq, h, map_zero])
        have hdvd : Q.coeff 0 ∣ Polynomial.C (-d) := by
          refine ⟨P.coeff 2, ?_⟩
          have hc := congrArg (fun R => R.coeff 2) hPQ
          rw [hFcoeff2, hQeq, Polynomial.coeff_mul_C, mul_comm] at hc
          exact hc
        have hdegle : (Q.coeff 0).natDegree ≤ (Polynomial.C (-d) : Polynomial K).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd hmd
        rw [Polynomial.natDegree_C] at hdegle
        have hdeg0 : (Q.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero hdegle
        have hqc : Q.coeff 0 = Polynomial.C ((Q.coeff 0).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hqcne : (Q.coeff 0).coeff 0 ≠ 0 := fun h => hQ0ne (by rw [hqc, h, map_zero])
        rw [hQeq, hqc]
        exact (isUnit_iff_ne_zero.mpr hqcne).map Polynomial.C |>.map Polynomial.C
      · exfalso
        have hP1 : P.natDegree = 1 := by omega
        have hQ1 : Q.natDegree = 1 := by omega
        set u : Polynomial K := P.coeff 1
        set p0 : Polynomial K := P.coeff 0
        set v : Polynomial K := Q.coeff 1
        set q0 : Polynomial K := Q.coeff 0
        have hPform : P = Polynomial.C u * Polynomial.X + Polynomial.C p0 := by
          ext n
          match n with
          | 0 => simp [p0]
          | 1 => simp [u]
          | n + 2 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 2)]
            simp
        have hQform : Q = Polynomial.C v * Polynomial.X + Polynomial.C q0 := by
          ext n
          match n with
          | 0 => simp [q0]
          | 1 => simp [v]
          | n + 2 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n + 2)]
            simp
        have hmulPQ : P * Q =
            Polynomial.C (u * v) * Polynomial.X ^ 2 +
            Polynomial.C (u * q0 + v * p0) * Polynomial.X + Polynomial.C (p0 * q0) := by
          rw [hPform, hQform]
          simp only [map_mul, map_add]
          ring
        have huv : u * v = Polynomial.C (-d) := by
          have hc := congrArg (fun R => R.coeff 2) hPQ
          rw [hFcoeff2, hmulPQ] at hc
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
          simpa using hc.symm
        have hlin : u * q0 + v * p0 = 0 := by
          have hc := congrArg (fun R => R.coeff 1) hPQ
          rw [hFcoeff1, hmulPQ] at hc
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
          simpa using hc.symm
        have hconst : p0 * q0 = g := by
          have hc := congrArg (fun R => R.coeff 0) hPQ
          rw [hFcoeff0, hmulPQ] at hc
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
          simpa using hc.symm
        have hune : u ≠ 0 := fun h => hmd (by rw [← huv, h, zero_mul])
        have hvne : v ≠ 0 := fun h => hmd (by rw [← huv, h, mul_zero])
        have huvdeg : u.natDegree + v.natDegree = 0 := by
          rw [← Polynomial.natDegree_mul hune hvne, huv, Polynomial.natDegree_C]
        have hu0 : u.natDegree = 0 := by omega
        have hv0 : v.natDegree = 0 := by omega
        have hgdeg : g.natDegree = 3 := cubic_natDegree a b
        have hgne : g ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hgdeg; omega
        have hp0ne : p0 ≠ 0 := fun h => hgne (by rw [← hconst, h, zero_mul])
        have hrel : u * g = (-v) * p0 ^ 2 := by
          calc u * g = u * (p0 * q0) := by rw [hconst]
            _ = p0 * (u * q0) := by ring
            _ = p0 * (-(v * p0)) := by rw [eq_neg_of_add_eq_zero_left hlin]
            _ = (-v) * p0 ^ 2 := by ring
        have hdegL : (u * g).natDegree = 3 := by
          rw [Polynomial.natDegree_mul hune hgne, hu0, zero_add, hgdeg]
        have hdegR : ((-v) * p0 ^ 2).natDegree = 2 * p0.natDegree := by
          rw [Polynomial.natDegree_mul (neg_ne_zero.mpr hvne) (pow_ne_zero 2 hp0ne),
            Polynomial.natDegree_neg, hv0, zero_add, Polynomial.natDegree_pow]
        rw [hrel] at hdegL
        omega

/-- The total degree of `curvePoly K a b d` over any nontrivial commutative ring `K` is `3`. -/
theorem curvePoly_totalDegree {K : Type*} [CommRing K] [Nontrivial K] (a b d : K) :
    (curvePoly K a b d).totalDegree = 3 := by
  apply le_antisymm
  · unfold curvePoly
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
        norm_num
    · rw [MvPolynomial.totalDegree_C]; norm_num
  · have hcoeff : (curvePoly K a b d).coeff (Finsupp.single (0 : Fin 2) 3) = 1 := by
      unfold curvePoly
      have hX03 : MvPolynomial.X (0 : Fin 2) ^ 3 =
          (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3) (1 : K)) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      have hX12 : MvPolynomial.C d * MvPolynomial.X (1 : Fin 2) ^ 2 =
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) d := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one, MvPolynomial.C_mul_monomial, mul_one]
      have hX01 : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) a := by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
      have hCb : (MvPolynomial.C b : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 b := rfl
      rw [hX03, hX12, hX01, hCb]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_monomial]
      have h1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 3 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have h2 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 3 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have h3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 3 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [h1, h2, h3]
    have hmem : Finsupp.single (0 : Fin 2) 3 ∈ (curvePoly K a b d).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; exact one_ne_zero
    have hle := MvPolynomial.le_totalDegree hmem
    simpa using hle

/-- Elementary `log` bound: `Real.log y ≤ (1 / α) * y ^ α` for all `y > 0` and `α > 0`. -/
lemma log_le_rpow_div (y α : ℝ) (hy : 0 < y) (hα : 0 < α) :
    Real.log y ≤ y ^ α / α := by
  have h1 : Real.log (y ^ α) ≤ y ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)
  rw [Real.log_rpow hy] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- On `x^3 - d w^2 + a x + b = 0` with `|a| ≤ H₀ X^2`, `|b| ≤ H₀ X^3`, `|x| ≤ X`,
`X ≥ 1`, `d ≠ 0`, we have `|w| ≤ √(1 + 2 H₀) * X^(3/2) / √|d|`. -/
lemma abs_w_le_of_curve (H₀ X : ℝ) (hH₀ : 0 ≤ H₀) (hX : 1 ≤ X)
    (a b d x w : ℤ) (ha : |(a : ℝ)| ≤ H₀ * X ^ 2) (hb : |(b : ℝ)| ≤ H₀ * X ^ 3)
    (hd : d ≠ 0)
    (hcurve : x ^ 3 - d * w ^ 2 + a * x + b = 0) (hx : |(x : ℝ)| ≤ X) :
    |(w : ℝ)| ≤ Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) / Real.sqrt |(d : ℝ)| := by
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hdpos : 0 < |(d : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd)
  have h12H : 0 ≤ 1 + 2 * H₀ := by linarith
  have hcurveR : (d : ℝ) * (w : ℝ) ^ 2 = (x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ) + (b : ℝ) := by
    have h : ((x ^ 3 - d * w ^ 2 + a * x + b : ℤ) : ℝ) = 0 := by exact_mod_cast hcurve
    push_cast at h; linarith
  have hdw : |(d : ℝ)| * (w : ℝ) ^ 2 ≤ (1 + 2 * H₀) * X ^ 3 := by
    have heq : |(d : ℝ)| * (w : ℝ) ^ 2 = |(x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ) + (b : ℝ)| := by
      rw [← hcurveR, abs_mul, abs_of_nonneg (sq_nonneg (w : ℝ))]
    rw [heq]
    have htri : |(x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ) + (b : ℝ)| ≤
        |(x : ℝ)| ^ 3 + |(a : ℝ)| * |(x : ℝ)| + |(b : ℝ)| := by
      calc |(x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ) + (b : ℝ)|
          ≤ |(x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ)| + |(b : ℝ)| := abs_add_le _ _
        _ ≤ |(x : ℝ) ^ 3| + |(a : ℝ) * (x : ℝ)| + |(b : ℝ)| := by linarith [abs_add_le ((x : ℝ) ^ 3) ((a : ℝ) * (x : ℝ))]
        _ = |(x : ℝ)| ^ 3 + |(a : ℝ)| * |(x : ℝ)| + |(b : ℝ)| := by rw [abs_pow, abs_mul]
    have hx3 : |(x : ℝ)| ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
    have hax : |(a : ℝ)| * |(x : ℝ)| ≤ H₀ * X ^ 3 := by
      calc |(a : ℝ)| * |(x : ℝ)| ≤ (H₀ * X ^ 2) * X :=
            mul_le_mul ha hx (abs_nonneg _) (mul_nonneg hH₀ (sq_nonneg X))
        _ = H₀ * X ^ 3 := by ring
    have hb3 : |(b : ℝ)| ≤ H₀ * X ^ 3 := hb
    linarith
  have hw2 : (w : ℝ) ^ 2 ≤ (Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) / Real.sqrt |(d : ℝ)|) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt h12H, Real.sq_sqrt hdpos.le,
      ← Real.rpow_natCast (X ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]
    norm_num
    rw [le_div_iff₀ hdpos]
    linarith
  exact abs_le_of_sq_le_sq hw2 (by positivity)

/-- **Uniform CCDN curve bound for `x^3 - d w^2 + a x + b = 0`.**
Directly from `CCDN.planeCurveBound`: for every `H₀ ≥ 0`, there is `C > 0` such that
every integral point set `S` on `x^3 - d w^2 + a x + b = 0` (`|a|, |b| ≤ H₀`, `d ≠ 0`, `|x| ≤ X`,
`X ≥ 1`) satisfies
`S.card ≤ C * (X^(1/2) / |d|^(1/6) + X^(1/3)) * log(2 X)`. -/
theorem bucket_card_le_ccdn (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 → d ≠ 0 →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤
          C * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) *
            Real.log (2 * X) := by
  obtain ⟨C_ccdn, hC_ccdn, hplane⟩ := CCDN.planeCurveBound
  let M : ℝ := 1 + Real.sqrt (1 + 2 * H₀)
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [Real.sqrt_nonneg (1 + 2 * H₀)]
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let Klog : ℝ := (Real.log M + 3) / Real.log 2 + 3 / 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKlog_pos : 0 < Klog := by
    dsimp [Klog]
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
    positivity
  let C_out : ℝ := C_ccdn * 27 * (1 + 2 * H₀) ^ ((1 : ℝ) / 6) * Klog
  refine ⟨C_out, by positivity, ?_⟩
  intro X a b d S hX ha hb hd hF hx
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have hdpos : 0 < |(d : ℝ)| := lt_of_lt_of_le zero_lt_one hd_ge1
  let W : ℝ := Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) / Real.sqrt |(d : ℝ)|
  let B : ℝ := max X W
  have hB1 : 1 ≤ B := le_trans hX (le_max_left X W)
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let f : MvPolynomial (Fin 2) ℚ := curvePoly ℚ (a : ℚ) (b : ℚ) (d : ℚ)
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hirr : Irreducible f := curvePoly_irreducible (a : ℚ) (b : ℚ) (d : ℚ) hdQ
  have hdeg : f.totalDegree = 3 := curvePoly_totalDegree (a : ℚ) (b : ℚ) (d : ℚ)
  have hdeg_pos : 0 < f.totalDegree := by rw [hdeg]; norm_num
  -- Embed `S` into `CCDN.integralPoints (CCDN.zeroLocus f) B`.
  let emb : ℤ × ℤ → CCDN.IntPoint 2 := fun q i => if i = 0 then q.1 else q.2
  have hemb_inj : Function.Injective emb := by
    intro q1 q2 h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [emb] at h0 h1
    exact Prod.ext h0 h1
  have hsub : S.image emb ⊆ CCDN.integralPoints (CCDN.zeroLocus f) B := by
    intro v hv
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hv
    rw [CCDN.mem_integralPoints]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change |(q.1 : ℝ)| ≤ B
        exact le_trans (hx q hqS) (le_max_left X W)
      · change |(q.2 : ℝ)| ≤ B
        have hw := abs_w_le_of_curve H₀ X hH₀ hX a b d q.1 q.2 ha hb hd (hF q hqS) (hx q hqS)
        exact le_trans hw (le_max_right X W)
    · change MvPolynomial.eval (CCDN.rationalPoint (emb q)) f = 0
      rw [eval_curvePoly]
      simp only [CCDN.rationalPoint, emb, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
      have hqZ := hF q hqS
      exact_mod_cast hqZ
  have hcard_le : S.card ≤ CCDN.count (CCDN.zeroLocus f) B := by
    calc S.card = (S.image emb).card := (Finset.card_image_of_injective S hemb_inj).symm
      _ ≤ (CCDN.integralPoints (CCDN.zeroLocus f) B).card := Finset.card_le_card hsub
  have hccdn := hplane f hirr hdeg_pos B hB1
  rw [CCDN.curveBound, hdeg] at hccdn
  have hS_ccdn : (S.card : ℝ) ≤
      C_ccdn * ((3 : ℝ) ^ 3 * B ^ (1 / (3 : ℝ)) * (Real.log B + 3)) :=
    le_trans (Nat.cast_le.mpr hcard_le) (by simpa using hccdn)
  -- Bound `B^(1/3)`.
  have hW_rpow : W ^ ((1 : ℝ) / 3) =
      (1 + 2 * H₀) ^ ((1 : ℝ) / 6) * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) := by
    have h12H : 0 ≤ 1 + 2 * H₀ := by linarith
    dsimp [W]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul h12H, ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hdpos.le]
    norm_num
    ring
  have h12H_ge1 : (1 : ℝ) ≤ (1 + 2 * H₀) ^ ((1 : ℝ) / 6) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hB_rpow : B ^ (1 / (3 : ℝ)) ≤
      (1 + 2 * H₀) ^ ((1 : ℝ) / 6) *
        (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) := by
    have hmax : B ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 3) + W ^ ((1 : ℝ) / 3) := by
      rcases le_total X W with hXW | hWX
      · rw [show B = W from max_eq_right hXW]
        linarith [Real.rpow_nonneg hXpos.le ((1 : ℝ) / 3)]
      · rw [show B = X from max_eq_left hWX]
        linarith [Real.rpow_nonneg (show 0 ≤ W by dsimp [W]; positivity) ((1 : ℝ) / 3)]
    rw [hW_rpow] at hmax
    have hX3 : X ^ ((1 : ℝ) / 3) ≤ (1 + 2 * H₀) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 3) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hXpos.le _) h12H_ge1
    linarith
  -- Bound `log B + 3 ≤ Klog * log(2 * X)`.
  have hB_le_MX : B ≤ M * X ^ ((3 : ℝ) / 2) := by
    have hXle : X ≤ X ^ ((3 : ℝ) / 2) := by
      calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ ≤ X ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have hXleM : X ≤ M * X ^ ((3 : ℝ) / 2) :=
      le_trans hXle (le_mul_of_one_le_left (Real.rpow_nonneg hXpos.le _) hM1)
    have hWleM : W ≤ M * X ^ ((3 : ℝ) / 2) := by
      dsimp [W, M]
      have hsqd : 1 ≤ Real.sqrt |(d : ℝ)| := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd_ge1
      calc Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) / Real.sqrt |(d : ℝ)|
          ≤ Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqd
        _ = Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) := div_one _
        _ ≤ (1 + Real.sqrt (1 + 2 * H₀)) * X ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hXpos.le _)
    exact max_le hXleM hWleM
  have hlog2X_ge : Real.log 2 ≤ Real.log (2 * X) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogB_le : Real.log B + 3 ≤ Klog * Real.log (2 * X) := by
    have h1 : Real.log B ≤ Real.log (M * X ^ ((3 : ℝ) / 2)) :=
      Real.log_le_log hBpos hB_le_MX
    rw [Real.log_mul hMpos.ne' (Real.rpow_pos_of_pos hXpos _).ne', Real.log_rpow hXpos] at h1
    have hlogX_le : Real.log X ≤ Real.log (2 * X) :=
      Real.log_le_log hXpos (by linarith)
    have hconst : Real.log M + 3 ≤ ((Real.log M + 3) / Real.log 2) * Real.log (2 * X) := by
      have hnonneg : 0 ≤ (Real.log M + 3) / Real.log 2 :=
        div_nonneg (by linarith [Real.log_nonneg hM1]) hlog2.le
      calc Real.log M + 3 = ((Real.log M + 3) / Real.log 2) * Real.log 2 := by
            field_simp [hlog2.ne']
        _ ≤ ((Real.log M + 3) / Real.log 2) * Real.log (2 * X) :=
            mul_le_mul_of_nonneg_left hlog2X_ge hnonneg
    dsimp [Klog]
    linarith
  -- Combine.
  have h3pow : (3 : ℝ) ^ 3 = 27 := by norm_num
  rw [h3pow] at hS_ccdn
  have hprod : B ^ (1 / (3 : ℝ)) * (Real.log B + 3) ≤
      ((1 + 2 * H₀) ^ ((1 : ℝ) / 6) *
        (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3))) *
      (Klog * Real.log (2 * X)) :=
    mul_le_mul hB_rpow hlogB_le (by linarith [Real.log_nonneg hB1]) (by positivity)
  calc (S.card : ℝ)
      ≤ C_ccdn * (27 * B ^ (1 / (3 : ℝ)) * (Real.log B + 3)) := hS_ccdn
    _ = C_ccdn * 27 * (B ^ (1 / (3 : ℝ)) * (Real.log B + 3)) := by ring
    _ ≤ C_ccdn * 27 * (((1 + 2 * H₀) ^ ((1 : ℝ) / 6) *
          (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3))) *
        (Klog * Real.log (2 * X))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = C_out * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) *
          Real.log (2 * X) := by dsimp [C_out]; ring

/-- **Unconditional large-`|d|` bucket bound (`|d| ≥ (log(2X))^6`).**
Directly from `bucket_card_le_ccdn`: `N_d(X) ≤ C(H₀) * √X`. -/
theorem bucket_card_le_large_d_sqrt (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 → d ≠ 0 →
        (Real.log (2 * X)) ^ 6 ≤ |(d : ℝ)| →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C * X ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, hccdn⟩ := bucket_card_le_ccdn H₀ hH₀
  refine ⟨C * (1 + 6 * (2 : ℝ) ^ ((1 : ℝ) / 6)), by positivity, ?_⟩
  intro X a b d S hX ha hb hd hd_ge hF hx
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hbase := hccdn X a b d S hX ha hb hd hF hx
  -- `|d|^(1/6) ≥ log(2X)`.
  have hd6 : Real.log (2 * X) ≤ |(d : ℝ)| ^ ((1 : ℝ) / 6) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hlog_pos.le 6) hd_ge (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (Real.log (2 * X)) 6, ← Real.rpow_mul hlog_pos.le] at h1
    norm_num at h1
    exact h1
  have hterm1 : (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) * Real.log (2 * X) ≤
      X ^ ((1 : ℝ) / 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le hlog_pos hd6)]
    exact mul_le_mul_of_nonneg_left hd6 (Real.rpow_nonneg hXpos.le _)
  -- `X^(1/3) * log(2X) ≤ 6 * 2^(1/6) * X^(1/2)`.
  have hlog_le : Real.log (2 * X) ≤ 6 * (2 * X) ^ ((1 : ℝ) / 6) := by
    have h := log_le_rpow_div (2 * X) (1 / 6) (by linarith) (by norm_num)
    linarith
  have hterm2 : X ^ ((1 : ℝ) / 3) * Real.log (2 * X) ≤
      6 * (2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 2) := by
    calc X ^ ((1 : ℝ) / 3) * Real.log (2 * X)
        ≤ X ^ ((1 : ℝ) / 3) * (6 * (2 * X) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hXpos.le _)
      _ = 6 * (2 : ℝ) ^ ((1 : ℝ) / 6) * (X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 6)) := by
          rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
      _ = 6 * (2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hXpos]; norm_num
  calc (S.card : ℝ)
      ≤ C * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) *
          Real.log (2 * X) := hbase
    _ = C * ((X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) * Real.log (2 * X) +
          X ^ ((1 : ℝ) / 3) * Real.log (2 * X)) := by ring
    _ ≤ C * (X ^ ((1 : ℝ) / 2) + 6 * (2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC.le
    _ = (C * (1 + 6 * (2 : ℝ) ^ ((1 : ℝ) / 6))) * X ^ ((1 : ℝ) / 2) := by ring

/-- **Unconditional large-`|d|` bucket bound with `δ = 1/48` saving (`|d| > X^(1/4)`).**
Directly from `CCDN.planeCurveBound`: `N_d(X) ≤ C(H₀) * X^(1/2 - 1/48) = C(H₀) * X^(23/48)`. -/
theorem bucket_card_le_large_d_saving (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
        X ^ ((1 : ℝ) / 4) < |(d : ℝ)| →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C * X ^ ((23 : ℝ) / 48) := by
  obtain ⟨C, hC, hccdn⟩ := bucket_card_le_ccdn H₀ hH₀
  refine ⟨C * (96 * (2 : ℝ) ^ ((1 : ℝ) / 48)), by positivity, ?_⟩
  intro X a b d S hX ha hb hd_gt hF hx
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hd : d ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hd_gt
    exact not_lt_of_ge (Real.rpow_nonneg hXpos.le _) hd_gt
  have hbase := hccdn X a b d S hX ha hb hd hF hx
  have hlog_pos : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  -- `|d|^(1/6) ≥ X^(1/24)`.
  have hd6 : X ^ ((1 : ℝ) / 24) ≤ |(d : ℝ)| ^ ((1 : ℝ) / 6) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hd_gt.le (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_mul hXpos.le] at h1
    norm_num at h1
    exact h1
  have hterm1 : X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) ≤ X ^ ((11 : ℝ) / 24) := by
    calc X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)
        ≤ X ^ ((1 : ℝ) / 2) / X ^ ((1 : ℝ) / 24) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hXpos.le _)
            (Real.rpow_pos_of_pos hXpos _) hd6
      _ = X ^ ((11 : ℝ) / 24) := by
          rw [← Real.rpow_sub hXpos]; norm_num
  have hterm2 : X ^ ((1 : ℝ) / 3) ≤ X ^ ((11 : ℝ) / 24) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hlog_le : Real.log (2 * X) ≤ 48 * (2 * X) ^ ((1 : ℝ) / 48) := by
    have h := log_le_rpow_div (2 * X) (1 / 48) (by linarith) (by norm_num)
    linarith
  calc (S.card : ℝ)
      ≤ C * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) *
          Real.log (2 * X) := hbase
    _ ≤ C * (2 * X ^ ((11 : ℝ) / 24)) * (48 * (2 * X) ^ ((1 : ℝ) / 48)) := by
          apply mul_le_mul _ hlog_le hlog_pos (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = C * (96 * (2 : ℝ) ^ ((1 : ℝ) / 48)) * (X ^ ((11 : ℝ) / 24) * X ^ ((1 : ℝ) / 48)) := by
          rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
    _ = (C * (96 * (2 : ℝ) ^ ((1 : ℝ) / 48))) * X ^ ((23 : ℝ) / 48) := by
          rw [← Real.rpow_add hXpos]; norm_num

/-! ## Section 2: Multi-prime weighted-basis small-`|d|` bucket bound (removing `log X`) -/

open EllipticCoverage.M2PlanarBucketB EllipticCoverage.M2PlanarBucketUncond
  EllipticCoverage.M3SmallDBucket

/-- Any strictly monotone function `f : Fin s → Fin s` is the identity. -/
private lemma strictMono_fin_eq_id {s : ℕ} {f : Fin s → Fin s} (hf : StrictMono f) (k : Fin s) :
    f k = k := by
  have hle : ∀ i : Fin s, i ≤ f i := fun i => hf.id_le i
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf.injective
  have hsum : ∑ i : Fin s, (f i).val = ∑ i : Fin s, i.val :=
    Fintype.sum_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
  by_contra hne
  have hlt : k.val < (f k).val := lt_of_le_of_ne (hle k) (fun h => hne (Fin.ext h).symm)
  have hstrict : ∑ i : Fin s, i.val < ∑ i : Fin s, (f i).val :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨k, Finset.mem_univ k, hlt⟩
  omega

/-- For a square integer matrix `A : Matrix (Fin s) (Fin s) ℤ`, `Int.Matrix.minorGcd A`
divides `A.det`. -/
lemma minorGcd_dvd_det {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) :
    Int.Matrix.minorGcd A ∣ A.det := by
  classical
  rw [CCDN.minorGcd_eq_gcd_plucker]
  let u : Set.powersetCard (Fin s) s := ⟨Finset.univ, by simp⟩
  have hdvd : (Finset.univ : Finset (Set.powersetCard (Fin s) s)).gcd
      (exteriorPower.plucker s A.row) ∣ exteriorPower.plucker s A.row u :=
    Finset.gcd_dvd (Finset.mem_univ u)
  rw [Matrix.plucker_row_eq_det_submatrix] at hdvd
  have hsub : A.submatrix id
      ((u : Finset (Fin s)).orderEmbOfFin (Set.powersetCard.card_eq u)) = A := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    congr 1
    exact strictMono_fin_eq_id
      ((u : Finset (Fin s)).orderEmbOfFin (Set.powersetCard.card_eq u)).strictMono j
  rwa [hsub] at hdvd

/-- `x`-Hensel divisibility for an arbitrary `m × m` submatrix of the Basis B evaluation matrix
whose rows all lie in one residue class mod `p` with `p ∤ 3 x₀^2 + a`. -/
lemma det_submatrix_dvd_same_class_x
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E m : ℕ)
    (hD0 : ¬ (p : ℤ) ∣ 3 * x0 ^ 2 + a)
    (ps : Fin m → ℤ × ℤ) (col : Fin m → BasisBIdx E)
    (hcurve : ∀ i, (ps i).1 ^ 3 - d * (ps i).2 ^ 2 + a * (ps i).1 + b = 0)
    (hx : ∀ i, (p : ℤ) ∣ (ps i).1 - x0)
    (hw : ∀ i, (p : ℤ) ∣ (ps i).2 - w0) :
    (p : ℤ) ^ (m * (m - 1) / 2) ∣
      (Matrix.of (fun i j : Fin m => (ps i).1 ^ bI (col j) * (ps i).2 ^ bJ (col j))).det := by
  classical
  let K : ℕ := m * (m - 1) / 2
  choose e he using fun n =>
    EllipticCoverage.M2PlanarDetClose.exists_inv_mod_pow p hp (3 * x0 ^ 2 + a) hD0 n
  let τ : Polynomial ℤ := henselTau d a b x0 w0 e K
  let t : Fin m → ℤ := fun i => (ps i).2 - w0
  let M : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of (fun i j => (ps i).1 ^ bI (col j) * (ps i).2 ^ bJ (col j))
  let N : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of (fun i j => (basisBPolyX E x0 w0 τ (col j)).eval (t i))
  have hspec : ∀ i, ((p : ℤ) ^ K) ∣ (ps i).1 - x0 - τ.eval ((ps i).2 - w0) := fun i =>
    hensel_tau_spec p hp d a b x0 w0 hD0 e he (ps i).1 (ps i).2 (hcurve i) (hx i) (hw i) K
  have hN : ((p : ℤ) ^ K) ∣ N.det := by
    have h := EllipticCoverage.M2PlanarDetClose.det_poly_eval_dvd (p : ℤ) t
      (fun j => basisBPolyX E x0 w0 τ (col j)) hw
    simpa [K, N, Fintype.card_fin] using h
  have hcongr : ∀ i j, ((p : ℤ) ^ K) ∣ M i j - N i j := by
    intro i j
    have ht : w0 + t i = (ps i).2 := by simp [t]
    have hdiff : M i j - N i j =
        ((ps i).1 ^ bI (col j) - (x0 + τ.eval (t i)) ^ bI (col j)) * (ps i).2 ^ bJ (col j) := by
      simp [M, N, basisBPolyX, ht]
      ring
    rw [hdiff]
    apply dvd_mul_of_dvd_left
    have hbase : ((p : ℤ) ^ K) ∣ (ps i).1 - (x0 + τ.eval (t i)) := by
      rw [show (ps i).1 - (x0 + τ.eval (t i)) = (ps i).1 - x0 - τ.eval (t i) by ring]
      exact hspec i
    exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)
  have hdiff := EllipticCoverage.M2PlanarDetClose.det_congr_mod M N p K hcongr
  have hM := dvd_add hN hdiff
  simpa only [add_sub_cancel, M, K] using hM

/-- `w`-Hensel divisibility for an arbitrary `m × m` submatrix of the Basis B evaluation matrix
whose rows all lie in one residue class mod `p` with `p ∤ 2 d w₀`. -/
lemma det_submatrix_dvd_same_class_w
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E m : ℕ)
    (hD0 : ¬ (p : ℤ) ∣ 2 * d * w0)
    (ps : Fin m → ℤ × ℤ) (col : Fin m → BasisBIdx E)
    (hcurve : ∀ i, (ps i).1 ^ 3 - d * (ps i).2 ^ 2 + a * (ps i).1 + b = 0)
    (hx : ∀ i, (p : ℤ) ∣ (ps i).1 - x0)
    (hw : ∀ i, (p : ℤ) ∣ (ps i).2 - w0) :
    (p : ℤ) ^ (m * (m - 1) / 2) ∣
      (Matrix.of (fun i j : Fin m => (ps i).1 ^ bI (col j) * (ps i).2 ^ bJ (col j))).det := by
  classical
  let K : ℕ := m * (m - 1) / 2
  choose e he using fun n =>
    EllipticCoverage.M2PlanarDetClose.exists_inv_mod_pow p hp (2 * d * w0) hD0 n
  let σ : Polynomial ℤ := EllipticCoverage.M2PlanarDetClose.henselSigma d a b x0 w0 e K
  let t : Fin m → ℤ := fun i => (ps i).1 - x0
  let polyW : BasisBIdx E → Polynomial ℤ :=
    fun c => (Polynomial.C x0 + Polynomial.X) ^ bI c * (Polynomial.C w0 + σ) ^ bJ c
  let M : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of (fun i j => (ps i).1 ^ bI (col j) * (ps i).2 ^ bJ (col j))
  let N : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of (fun i j => (polyW (col j)).eval (t i))
  have hspec : ∀ i, ((p : ℤ) ^ K) ∣ (ps i).2 - w0 - σ.eval ((ps i).1 - x0) := fun i =>
    EllipticCoverage.M2PlanarDetClose.hensel_sigma_spec p hp d a b x0 w0 hD0 e he
      (ps i).1 (ps i).2 (hcurve i) (hx i) (hw i) K
  have hN : ((p : ℤ) ^ K) ∣ N.det := by
    have h := EllipticCoverage.M2PlanarDetClose.det_poly_eval_dvd (p : ℤ) t
      (fun j => polyW (col j)) hx
    simpa [K, N, Fintype.card_fin] using h
  have hcongr : ∀ i j, ((p : ℤ) ^ K) ∣ M i j - N i j := by
    intro i j
    have ht : x0 + t i = (ps i).1 := by simp [t]
    have hdiff : M i j - N i j =
        (ps i).1 ^ bI (col j) * ((ps i).2 ^ bJ (col j) - (w0 + σ.eval (t i)) ^ bJ (col j)) := by
      simp [M, N, polyW, ht]
      ring
    rw [hdiff]
    apply dvd_mul_of_dvd_right
    have hbase : ((p : ℤ) ^ K) ∣ (ps i).2 - (w0 + σ.eval (t i)) := by
      rw [show (ps i).2 - (w0 + σ.eval (t i)) = (ps i).2 - w0 - σ.eval (t i) by ring]
      exact hspec i
    exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)
  have hdiff := EllipticCoverage.M2PlanarDetClose.det_congr_mod M N p K hcongr
  have hM := dvd_add hN hdiff
  simpa only [add_sub_cancel, M, K] using hM

/-- Nonsingular same-class submatrix divisibility: if `p ∤ 2 d (4 a^3 + 27 b^2)` and
`p ∣ x₀^3 - d w₀^2 + a x₀ + b`, then every `m × m` submatrix on points in class `(x₀, w₀)`
has determinant divisible by `p ^ (m * (m - 1) / 2)`. -/
lemma det_submatrix_dvd_same_class_nonsingular
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E m : ℕ)
    (hbad : ¬ (p : ℤ) ∣ 2 * d * (4 * a ^ 3 + 27 * b ^ 2))
    (hF0 : (p : ℤ) ∣ x0 ^ 3 - d * w0 ^ 2 + a * x0 + b)
    (ps : Fin m → ℤ × ℤ) (col : Fin m → BasisBIdx E)
    (hcurve : ∀ i, (ps i).1 ^ 3 - d * (ps i).2 ^ 2 + a * (ps i).1 + b = 0)
    (hx : ∀ i, (p : ℤ) ∣ (ps i).1 - x0)
    (hw : ∀ i, (p : ℤ) ∣ (ps i).2 - w0) :
    (p : ℤ) ^ (m * (m - 1) / 2) ∣
      (Matrix.of (fun i j : Fin m => (ps i).1 ^ bI (col j) * (ps i).2 ^ bJ (col j))).det := by
  have hpprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2d : ¬ (p : ℤ) ∣ 2 * d := fun h =>
    hbad (by simpa [mul_assoc] using dvd_mul_of_dvd_left h (4 * a ^ 3 + 27 * b ^ 2))
  have hpdisc : ¬ (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 := fun h =>
    hbad (by simpa [mul_assoc] using dvd_mul_of_dvd_right h (2 * d))
  by_cases hw0 : (p : ℤ) ∣ 2 * d * w0
  · have hD0x : ¬ (p : ℤ) ∣ 3 * x0 ^ 2 + a := by
      intro hD0
      have hw0' : (p : ℤ) ∣ w0 := (hpprime.dvd_or_dvd hw0).resolve_left hp2d
      have hbase : (p : ℤ) ∣ x0 ^ 3 + a * x0 + b := by
        have hd2 : (p : ℤ) ∣ d * w0 ^ 2 :=
          dvd_mul_of_dvd_right (by rw [pow_two]; exact dvd_mul_of_dvd_left hw0' _) d
        have hsub := dvd_add hF0 hd2
        simpa [sub_add_cancel, add_assoc, add_comm, add_left_comm] using hsub
      have hdisc : (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
        rw [four_a_cubed_add_27_b_sq_eq a b x0]
        exact dvd_add
          (dvd_mul_of_dvd_right hbase (27 * b - 18 * a * x0))
          (dvd_mul_of_dvd_right hD0 (4 * a ^ 2 + 6 * a * x0 ^ 2 - 9 * b * x0))
      exact hpdisc hdisc
    exact det_submatrix_dvd_same_class_x p hp d a b x0 w0 E m hD0x ps col hcurve hx hw
  · exact det_submatrix_dvd_same_class_w p hp d a b x0 w0 E m hw0 ps col hcurve hx hw

/-- Cauchy-Schwarz lower bound for the sum of triangular numbers `∑ s_i (s_i - 1) / 2`. -/
lemma sum_choose_two_ge {c : ℕ} (hc : 0 < c) (s : Fin c → ℕ) :
    ((∑ i, s i : ℕ) : ℝ) ^ 2 / (2 * (c : ℝ)) - ((∑ i, s i : ℕ) : ℝ) / 2 ≤
      ((∑ i, s i * (s i - 1) / 2 : ℕ) : ℝ) := by
  have heven : ∀ n : ℕ, 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    intro n
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2sum : (2 : ℝ) * ((∑ i, s i * (s i - 1) / 2 : ℕ) : ℝ) =
      (∑ i : Fin c, (s i : ℝ) ^ 2) - ((∑ i, s i : ℕ) : ℝ) := by
    have hnat : 2 * ∑ i : Fin c, s i * (s i - 1) / 2 = ∑ i : Fin c, s i * (s i - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => heven (s i))
    have hR : (2 : ℝ) * ((∑ i, s i * (s i - 1) / 2 : ℕ) : ℝ) =
        ∑ i : Fin c, ((s i * (s i - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hR, Nat.cast_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hsi : s i with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hcs : ((∑ i : Fin c, (s i : ℝ)) ^ 2) ≤ (c : ℝ) * ∑ i : Fin c, (s i : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ∑ i : Fin c, ∑ j : Fin c, ((s i : ℝ) - (s j : ℝ)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have hexp : ∑ i : Fin c, ∑ j : Fin c, ((s i : ℝ) - (s j : ℝ)) ^ 2 =
        2 * ((c : ℝ) * (∑ i : Fin c, (s i : ℝ) ^ 2) - (∑ i : Fin c, (s i : ℝ)) ^ 2) := by
      have h1 : ∀ i : Fin c, ∑ j : Fin c, ((s i : ℝ) - (s j : ℝ)) ^ 2 =
          (c : ℝ) * (s i : ℝ) ^ 2 - 2 * (s i : ℝ) * (∑ j : Fin c, (s j : ℝ)) +
            ∑ j : Fin c, (s j : ℝ) ^ 2 := by
        intro i
        have hsub : ∀ j : Fin c, ((s i : ℝ) - (s j : ℝ)) ^ 2 =
            (s i : ℝ) ^ 2 - 2 * (s i : ℝ) * (s j : ℝ) + (s j : ℝ) ^ 2 := fun j => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [show (∑ x : Fin c, 2 * (s x : ℝ)) = 2 * ∑ x : Fin c, (s x : ℝ) from
        (Finset.mul_sum _ _ _).symm]
      ring
    linarith
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hsumsq : ((∑ i, s i : ℕ) : ℝ) ^ 2 / (c : ℝ) ≤ ∑ i : Fin c, (s i : ℝ) ^ 2 := by
    rw [div_le_iff₀ hcpos, Nat.cast_sum]
    linarith
  have hdiv : ((∑ i, s i : ℕ) : ℝ) ^ 2 / (2 * (c : ℝ)) =
      (((∑ i, s i : ℕ) : ℝ) ^ 2 / (c : ℝ)) / 2 := by
    rw [div_div, mul_comm]
  linarith

/-- Mod-`p` curve point set for `x^3 - d w^2 + a x + b = 0`. -/
def modPCurve (p : ℕ) [NeZero p] (a b d : ℤ) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun q : ZMod p × ZMod p =>
    q.1 ^ 3 - (d : ZMod p) * q.2 ^ 2 + (a : ZMod p) * q.1 + (b : ZMod p) = 0)

/-- Stepanov / CCDN finite-field bound on `modPCurve`: for any prime `p > 2187` with `p ∤ d`,
`(modPCurve p a b d).card ≤ p + 1467 * √p`. -/
lemma card_modPCurve_le_stepanov (p : ℕ) [NeZero p] (hp : p.Prime) (hp_gt : 2187 < p)
    (a b d : ℤ) (hpd : ¬ (p : ℤ) ∣ d) :
    ((modPCurve p a b d).card : ℝ) ≤ (p : ℝ) + 1467 * Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : MvPolynomial (Fin 2) (ZMod p) := curvePoly (ZMod p) (a : ZMod p) (b : ZMod p) (d : ZMod p)
  have hd_ne : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  have hirr : Irreducible f := curvePoly_irreducible (a : ZMod p) (b : ZMod p) (d : ZMod p) hd_ne
  have hdeg : f.totalDegree = 3 := curvePoly_totalDegree (a : ZMod p) (b : ZMod p) (d : ZMod p)
  have hthresh : CCDN.stepanovThreshold (f.totalDegree : ℝ) < (p : ℝ) := by
    rw [hdeg, CCDN.stepanovThreshold]
    have hpR : (2187 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
    norm_num
    linarith
  let z : {q : ZMod p × ZMod p // q ∈ modPCurve p a b d} → Fin 2 → ZMod p :=
    fun q i => if i = 0 then q.1.1 else q.1.2
  have hz_inj : Function.Injective z := by
    intro q1 q2 h
    apply Subtype.ext
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [z] at h0 h1
    exact Prod.ext h0 h1
  have hz_zero : ∀ q, MvPolynomial.eval (z q) f = 0 := by
    intro q
    rw [eval_curvePoly]
    have hmem := (Finset.mem_filter.mp (show q.1 ∈ Finset.univ.filter _ from q.2)).2
    simpa [z] using hmem
  have hbound := CCDN.plane_finite_field_card_bound p f hirr hthresh z hz_inj hz_zero
  rw [Fintype.card_coe, hdeg, CCDN.planeResidueConstant] at hbound
  norm_num at hbound
  nlinarith [Real.sqrt_nonneg (p : ℝ)]

/-- **Multi-class `p`-adic determinant divisibility for `WBIdx E`.**
Combines `CCDN.residue_prime_powers_dvd_minorGcd` + `minorGcd_dvd_det` +
`det_submatrix_dvd_same_class_nonsingular` + Cauchy-Schwarz. -/
theorem det_WBIdx_multi_class_dvd
    (p : ℕ) [NeZero p] (hp : p.Prime) (a b d : ℤ) (E : ℕ) (hE : 1 ≤ E)
    (hbad : ¬ (p : ℤ) ∣ 2 * d * (4 * a ^ 3 + 27 * b ^ 2))
    (ps : WBIdx E → ℤ × ℤ)
    (hcurve : ∀ i, (ps i).1 ^ 3 - d * (ps i).2 ^ 2 + a * (ps i).1 + b = 0) :
    ∃ e : ℕ,
      (p : ℤ) ^ e ∣
        (Matrix.of (fun i j : WBIdx E => (ps i).1 ^ bI j * (ps i).2 ^ bJ j)).det ∧
      0 < (modPCurve p a b d).card ∧
      ((6 * E : ℝ) ^ 2 / (2 * ((modPCurve p a b d).card : ℝ)) - (6 * E : ℝ) / 2) ≤ (e : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set k := Fintype.card (WBIdx E)
  have hk_eq : k = 6 * E := card_WBIdx E hE
  let eqv := Fintype.equivFin (WBIdx E)
  let A : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of (fun i j => (ps (eqv.symm i)).1 ^ bI (eqv.symm j) *
      (ps (eqv.symm i)).2 ^ bJ (eqv.symm j))
  have hdet_eq : A.det =
      (Matrix.of (fun i j : WBIdx E => (ps i).1 ^ bI j * (ps i).2 ^ bJ j)).det := by
    exact Matrix.det_submatrix_equiv_self eqv.symm
      (Matrix.of (fun i j : WBIdx E => (ps i).1 ^ bI j * (ps i).2 ^ bJ j))
  -- Residue classes on `modPCurve p a b d`.
  let R := modPCurve p a b d
  have hcls_mem : ∀ i : Fin k, (((ps (eqv.symm i)).1 : ZMod p), ((ps (eqv.symm i)).2 : ZMod p)) ∈ R := by
    intro i
    change (((ps (eqv.symm i)).1 : ZMod p), ((ps (eqv.symm i)).2 : ZMod p)) ∈ Finset.univ.filter _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc := hcurve (eqv.symm i)
    have hz : (((ps (eqv.symm i)).1 ^ 3 - d * (ps (eqv.symm i)).2 ^ 2 +
        a * (ps (eqv.symm i)).1 + b : ℤ) : ZMod p) = 0 := by rw [hc]; simp
    simpa using hz
  have hRpos : 0 < R.card := by
    have hkpos : 0 < k := by rw [hk_eq]; omega
    exact Finset.card_pos.mpr ⟨_, hcls_mem ⟨0, hkpos⟩⟩
  let eqvR := Fintype.equivFin {q : ZMod p × ZMod p // q ∈ R}
  set c := Fintype.card {q : ZMod p × ZMod p // q ∈ R}
  have hc_eq : c = R.card := Fintype.card_coe R
  let label : Fin k → Fin c := fun i => eqvR ⟨_, hcls_mem i⟩
  let s : Fin c → ℕ := fun i => Fintype.card {j : Fin k // label j = i}
  let exp : Fin c → ℕ := fun i => s i * (s i - 1) / 2
  have hblock : ∀ i : Fin c, ∀ col : Fin (s i) → Fin k,
      (p : ℤ) ^ exp i ∣ (A.submatrix (CCDN.residueRows label i) col).det := by
    intro i col
    let q : ZMod p × ZMod p := (eqvR.symm i).1
    let x0 : ℤ := (q.1.val : ℤ)
    let w0 : ℤ := (q.2.val : ℤ)
    have hx0 : (x0 : ZMod p) = q.1 := by simp [x0]
    have hw0 : (w0 : ZMod p) = q.2 := by simp [w0]
    have hF0 : (p : ℤ) ∣ x0 ^ 3 - d * w0 ^ 2 + a * x0 + b := by
      have hqR := (Finset.mem_filter.mp (show q ∈ Finset.univ.filter _ from (eqvR.symm i).2)).2
      have hz : ((x0 ^ 3 - d * w0 ^ 2 + a * x0 + b : ℤ) : ZMod p) = 0 := by
        push_cast; rw [hx0, hw0]; exact hqR
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hrow_cls : ∀ r : Fin (s i),
        (((ps (eqv.symm (CCDN.residueRows label i r))).1 : ZMod p),
         ((ps (eqv.symm (CCDN.residueRows label i r))).2 : ZMod p)) = q := by
      intro r
      have hlab : label (CCDN.residueRows label i r) = i := CCDN.residueRows_label label i r
      have h1 := congrArg (fun t => (eqvR.symm t).1) hlab
      simpa [label, q] using h1
    have hx_dvd : ∀ r : Fin (s i),
        (p : ℤ) ∣ (ps (eqv.symm (CCDN.residueRows label i r))).1 - x0 := by
      intro r
      have h1 : ((ps (eqv.symm (CCDN.residueRows label i r))).1 : ZMod p) = (x0 : ZMod p) := by
        rw [hx0]; exact congrArg Prod.fst (hrow_cls r)
      have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp h1
      rw [Int.modEq_iff_dvd] at hm
      simpa [neg_sub] using dvd_neg.mpr hm
    have hw_dvd : ∀ r : Fin (s i),
        (p : ℤ) ∣ (ps (eqv.symm (CCDN.residueRows label i r))).2 - w0 := by
      intro r
      have h1 : ((ps (eqv.symm (CCDN.residueRows label i r))).2 : ZMod p) = (w0 : ZMod p) := by
        rw [hw0]; exact congrArg Prod.snd (hrow_cls r)
      have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp h1
      rw [Int.modEq_iff_dvd] at hm
      simpa [neg_sub] using dvd_neg.mpr hm
    exact det_submatrix_dvd_same_class_nonsingular p hp d a b x0 w0 (2 * E) (s i) hbad hF0
      (fun r => ps (eqv.symm (CCDN.residueRows label i r)))
      (fun j => eqv.symm (col j))
      (fun r => hcurve _) hx_dvd hw_dvd
  have hgcd_dvd : (p : ℤ) ^ (∑ i : Fin c, exp i) ∣ Int.Matrix.minorGcd A :=
    CCDN.residue_prime_powers_dvd_minorGcd A label (p : ℤ) exp hblock
  have hdet_dvd : (p : ℤ) ^ (∑ i : Fin c, exp i) ∣ A.det :=
    dvd_trans hgcd_dvd (minorGcd_dvd_det A)
  rw [hdet_eq] at hdet_dvd
  refine ⟨∑ i : Fin c, exp i, hdet_dvd, hRpos, ?_⟩
  have hsum_s : ∑ i : Fin c, s i = k := CCDN.sum_residue_class_sizes label
  have hcs := sum_choose_two_ge (hc := by rw [hc_eq]; exact hRpos) s
  rw [hsum_s, hk_eq] at hcs
  have hc_cast : (c : ℝ) = ((modPCurve p a b d).card : ℝ) := by exact_mod_cast hc_eq
  rw [← hc_cast]
  simpa [exp, Nat.cast_mul, Nat.cast_ofNat] using hcs

/-- **Singular `p`-adic determinant divisibility for `WBIdx E`.**

Unlike `det_WBIdx_multi_class_dvd`, this route keeps the plane equation over `ℤ` and
applies `CCDN.singular_reduction_minorGcd_card_bound`, which only needs `p ∤ d`.  The
resulting exponent denominator is `p + 1467 √p` (by `planeResidueBound` and the `+18`
singular correction). -/
theorem det_WBIdx_singular_dvd
    (p : ℕ) [NeZero p] (hp : p.Prime) (hp_gt : 2187 < p) (a b d : ℤ) (E : ℕ) (hE : 1 ≤ E)
    (hpd : ¬ (p : ℤ) ∣ d)
    (ps : WBIdx E → ℤ × ℤ)
    (hcurve : ∀ i, (ps i).1 ^ 3 - d * (ps i).2 ^ 2 + a * (ps i).1 + b = 0) :
    ∃ e : ℕ,
      (p : ℤ) ^ e ∣
        (Matrix.of (fun i j : WBIdx E => (ps i).1 ^ bI j * (ps i).2 ^ bJ j)).det ∧
      ((6 * E : ℝ) ^ 2 / (2 * ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) - (6 * E : ℝ)) ≤ (e : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set k := Fintype.card (WBIdx E)
  have hk_eq : k = 6 * E := card_WBIdx E hE
  have hk_pos : 0 < k := by rw [hk_eq]; omega
  let eqv := Fintype.equivFin (WBIdx E)
  let A : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of (fun i j => (ps (eqv.symm i)).1 ^ bI (eqv.symm j) *
      (ps (eqv.symm i)).2 ^ bJ (eqv.symm j))
  have hdet_eq : A.det =
      (Matrix.of (fun i j : WBIdx E => (ps i).1 ^ bI j * (ps i).2 ^ bJ j)).det := by
    exact Matrix.det_submatrix_equiv_self eqv.symm
      (Matrix.of (fun i j : WBIdx E => (ps i).1 ^ bI j * (ps i).2 ^ bJ j))
  let f : MvPolynomial (Fin 2) ℤ := curvePoly ℤ a b d
  let z : Fin k → Fin 2 → ℤ := fun i j =>
    if j = 0 then (ps (eqv.symm i)).1 else (ps (eqv.symm i)).2
  let g : Fin k → MvPolynomial (Fin 2) ℤ := fun j =>
    MvPolynomial.X 0 ^ bI (eqv.symm j) * MvPolynomial.X 1 ^ bJ (eqv.symm j)
  have hz : ∀ i, MvPolynomial.eval (z i) f = 0 := by
    intro i
    have h0 : z i 0 = (ps (eqv.symm i)).1 := by simp [z]
    have h1 : z i 1 = (ps (eqv.symm i)).2 := by simp [z]
    rw [eval_curvePoly, h0, h1]
    exact hcurve (eqv.symm i)
  have hA : A = Matrix.of (fun i j => MvPolynomial.eval (z i) (g j)) := by
    ext i j
    simp [A, g, z, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X]
  have hdeg : f.totalDegree = 3 := curvePoly_totalDegree a b d
  have hfmap : MvPolynomial.map (Int.castRingHom (ZMod p)) f =
      curvePoly (ZMod p) (a : ZMod p) (b : ZMod p) (d : ZMod p) := by
    simp [f, curvePoly]
  have hd_ne : (d : ZMod p) ≠ 0 := fun h =>
    hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  have hirr : Irreducible (MvPolynomial.map (Int.castRingHom (ZMod p)) f) := by
    rw [hfmap]
    exact curvePoly_irreducible (a : ZMod p) (b : ZMod p) (d : ZMod p) hd_ne
  have hchar : f.totalDegree < p := by
    rw [hdeg]; omega
  have hthresh : CCDN.stepanovThreshold (f.totalDegree : ℝ) < (p : ℝ) := by
    rw [hdeg, CCDN.stepanovThreshold]
    have hpR : (2187 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
    norm_num
    linarith
  have hres : (Nat.card (CCDN.PlaneResidue f p) : ℝ) ≤
      (p : ℝ) + 161 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt (p : ℝ) :=
    CCDN.planeResidueBound f (by rw [hdeg]; norm_num) p hp hthresh hirr
  have hcount : (Nat.card (CCDN.PlaneResidue f p) : ℝ) ≤
      (p : ℝ) + 1449 * Real.sqrt (p : ℝ) := by
    have hres' : (Nat.card (CCDN.PlaneResidue f p) : ℝ) ≤
        (p : ℝ) + 161 * ((3 : ℕ) : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
      simpa only [hdeg] using hres
    have h161 : (161 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = 1449 := by norm_num
    rw [h161] at hres'
    exact hres'
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
  obtain ⟨hm_pos, e, he_ge, he_dvd⟩ :=
    CCDN.singular_reduction_minorGcd_card_bound (s := k) (N := k) (p := p) hk_pos f g z hz hirr hchar
  have hmcast : ((Nat.card (CCDN.PlaneResidue f p) + f.totalDegree ^ 2 * (f.totalDegree - 1) : ℕ) : ℝ) =
      (Nat.card (CCDN.PlaneResidue f p) : ℝ) + 18 := by
    rw [hdeg]
    push_cast
    norm_num
  have hm_le : ((Nat.card (CCDN.PlaneResidue f p) + f.totalDegree ^ 2 * (f.totalDegree - 1) : ℕ) : ℝ) ≤
      (p : ℝ) + 1467 * Real.sqrt (p : ℝ) := by
    rw [hmcast]
    have h18 : (18 : ℝ) ≤ 18 * Real.sqrt (p : ℝ) := by nlinarith [hsqrt1]
    nlinarith [hcount, h18]
  have hmin : (p : ℤ) ^ e ∣ Int.Matrix.minorGcd A := by
    rw [hA]
    exact he_dvd
  have hdet : (p : ℤ) ^ e ∣ A.det := dvd_trans hmin (minorGcd_dvd_det A)
  rw [hdet_eq] at hdet
  refine ⟨e, hdet, ?_⟩
  have hkR : (k : ℝ) = 6 * (E : ℝ) := by rw [hk_eq]; push_cast; ring
  have hmR : (0 : ℝ) <
      ((Nat.card (CCDN.PlaneResidue f p) + f.totalDegree ^ 2 * (f.totalDegree - 1) : ℕ) : ℝ) := by
    exact_mod_cast hm_pos
  have hfrac :
      (k : ℝ) ^ 2 / (2 * ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) ≤
        (k : ℝ) ^ 2 /
          (2 * ((Nat.card (CCDN.PlaneResidue f p) + f.totalDegree ^ 2 * (f.totalDegree - 1) : ℕ) : ℝ)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg (k : ℝ)) (by positivity)
    linarith [hm_le]
  rw [hkR] at he_ge hfrac
  linarith only [he_ge, hfrac]

/-- Bound on `∑_{p ∣ B} log p / p` for any positive integer `B`:
`∑_{p ∈ B.primeFactors} log p / p ≤ log (1 + log B) + C_M + 1`. -/
lemma sum_log_div_primeFactors_le (B : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ B.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (1 + Real.log (B : ℝ)) + (Real.log 4 + 6 + CCDN.Mertens.E₁) + 1 := by
  classical
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlogB0 : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
  set L : ℝ := 1 + Real.log (B : ℝ)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let S_lo := B.primeFactors.filter (fun p => p ≤ ⌊L⌋₊)
  let S_hi := B.primeFactors.filter (fun p => ¬ p ≤ ⌊L⌋₊)
  have hsplit : ∑ p ∈ B.primeFactors, Real.log (p : ℝ) / (p : ℝ) =
      (∑ p ∈ S_lo, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not B.primeFactors (fun p => p ≤ ⌊L⌋₊)]
  -- Low primes: bounded by Mertens.
  have hlo : ∑ p ∈ S_lo, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log L + (Real.log 4 + 6 + CCDN.Mertens.E₁) := by
    have hsub : S_lo ⊆ (Finset.Ioc 0 ⌊L⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpprime.pos, hle⟩, hpprime⟩
    have h1 : ∑ p ∈ S_lo, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc 0 ⌊L⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    have hm := (abs_le.mp (CCDN.Mertens.prime_sum_bounded_error hL1)).2
    linarith
  -- High primes: each has `p > L`, so `∑ log p / p ≤ (1/L) * ∑ log p ≤ (log B)/L ≤ 1`.
  have hhi : ∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
    have h1 : ∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ S_hi, Real.log (p : ℝ) / L := by
      apply Finset.sum_le_sum
      intro p hp
      have hgt : ⌊L⌋₊ < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hLp : L ≤ (p : ℝ) := le_of_lt (Nat.lt_of_floor_lt hgt)
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hLpos hLp
    rw [← Finset.sum_div] at h1
    have hprod_le : (∏ p ∈ S_hi, p) ≤ B := by
      have hdvd1 : (∏ p ∈ S_hi, p) ∣ (∏ p ∈ B.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
      exact Nat.le_of_dvd (by omega) (dvd_trans hdvd1 (Nat.prod_primeFactors_dvd B))
    have hsum_log : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ Real.log (B : ℝ) := by
      have hprod_pos : (0 : ℝ) < ((∏ p ∈ S_hi, p : ℕ) : ℝ) := by
        have hpos : 0 < ∏ p ∈ S_hi, p :=
          Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        exact_mod_cast hpos
      have heq : ∑ p ∈ S_hi, Real.log (p : ℝ) = Real.log ((∏ p ∈ S_hi, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
      rw [heq]
      exact Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
    have hdiv_le : Real.log (B : ℝ) / L ≤ 1 := by
      rw [div_le_one hLpos]; dsimp [L]; linarith
    exact le_trans h1 (le_trans (div_le_div_of_nonneg_right hsum_log hLpos.le) hdiv_le)
  linarith

/-- Convergent tail bound: `∑_{p ≤ k} log p / (p * √p)` is uniformly bounded by an absolute
constant `4 * ∑' n : ℕ, 1 / (n : ℝ) ^ (5 / 4)`. -/
def steTailConst : ℝ := 1467 * 4 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((5 : ℝ) / 4)

private lemma steTailConst_nonneg : 0 ≤ steTailConst := by
  dsimp [steTailConst]
  have : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ ((5 : ℝ) / 4) :=
    tsum_nonneg (fun n => by positivity)
  positivity

/-- Lower bound on the Mertens-Stepanov sum over good primes `2187 < p ≤ k`, `p ∤ B`. -/
lemma sum_log_div_stepanov_ge (k B : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) :
    Real.log (k : ℝ) -
      (3 * (Real.log 4 + 6 + CCDN.Mertens.E₁) + Real.log 2187 + steTailConst + 1) -
      Real.log (1 + Real.log (B : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc 2187 k).filter (fun p => p.Prime ∧ ¬ p ∣ B),
        Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ)) := by
  classical
  let CM : ℝ := Real.log 4 + 6 + CCDN.Mertens.E₁
  let G := (Finset.Ioc 2187 k).filter (fun p => p.Prime ∧ ¬ p ∣ B)
  let All := (Finset.Ioc 0 k).filter Nat.Prime
  let Small := (Finset.Ioc 0 2187).filter Nat.Prime
  -- Step 1: `∑_{p ∈ All} log p / p ≤ ∑_{p ∈ G} log p / p + ∑_{p ∈ Small} log p / p + ∑_{p ∈ B.primeFactors} log p / p`.
  have hcover : All ⊆ G ∪ Small ∪ B.primeFactors := by
    intro p hp
    obtain ⟨hpIoc, hpP⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_Ioc] at hpIoc
    by_cases hle : p ≤ 2187
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpIoc.1, hle⟩, hpP⟩))
    · by_cases hdvd : p ∣ B
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpIoc.2⟩, hpP, hdvd⟩))
  have hsum_union_le : ∀ (A₁ A₂ : Finset ℕ),
      ∑ p ∈ A₁ ∪ A₂, Real.log (p : ℝ) / (p : ℝ) ≤
        (∑ p ∈ A₁, Real.log (p : ℝ) / (p : ℝ)) + (∑ p ∈ A₂, Real.log (p : ℝ) / (p : ℝ)) := by
    intro A₁ A₂
    have h := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := fun p => Real.log (p : ℝ) / (p : ℝ))
    have hnn : 0 ≤ ∑ p ∈ A₁ ∩ A₂, Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg (fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    linarith
  have hsum_all : ∑ p ∈ All, Real.log (p : ℝ) / (p : ℝ) ≤
      (∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ Small, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ B.primeFactors, Real.log (p : ℝ) / (p : ℝ)) := by
    have hnn : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / (p : ℝ) := fun p =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    calc ∑ p ∈ All, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ G ∪ Small ∪ B.primeFactors, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => hnn p)
      _ ≤ (∑ p ∈ G ∪ Small, Real.log (p : ℝ) / (p : ℝ)) +
            (∑ p ∈ B.primeFactors, Real.log (p : ℝ) / (p : ℝ)) :=
          hsum_union_le (G ∪ Small) B.primeFactors
      _ ≤ (∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ)) +
            (∑ p ∈ Small, Real.log (p : ℝ) / (p : ℝ)) +
            (∑ p ∈ B.primeFactors, Real.log (p : ℝ) / (p : ℝ)) := by
          linarith [hsum_union_le G Small]
  -- Step 2: Mertens lower bound on `All`, upper bound on `Small`, bad-prime bound on `B.primeFactors`.
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hall_ge : Real.log (k : ℝ) - CM ≤ ∑ p ∈ All, Real.log (p : ℝ) / (p : ℝ) := by
    have hm := (abs_le.mp (CCDN.Mertens.prime_sum_bounded_error hk1)).1
    have hfl : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
    rw [hfl] at hm
    dsimp [All, CM] at *
    linarith
  have hsmall_le : ∑ p ∈ Small, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log 2187 + CM := by
    have hm := (abs_le.mp (CCDN.Mertens.prime_sum_bounded_error (by norm_num : (1 : ℝ) ≤ 2187))).2
    have hfl : ⌊(2187 : ℝ)⌋₊ = 2187 := by norm_num
    rw [hfl] at hm
    dsimp [Small, CM] at *
    linarith
  have hbad_le := sum_log_div_primeFactors_le B hB
  -- Step 3: Difference `log p / p - log p / (p + 1467 √p) ≤ 1467 * 4 / p^(5/4)`.
  have hdiff : (∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ G, Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) ≤ steTailConst := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ p ∈ G,
        Real.log (p : ℝ) / (p : ℝ) - Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ)) ≤
          1467 * 4 * (1 / (p : ℝ) ^ ((5 : ℝ) / 4)) := by
      intro p hp
      have hppos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
      have hsqpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hppos
      have hdenom : 0 < (p : ℝ) + 1467 * Real.sqrt (p : ℝ) := by positivity
      have heq : Real.log (p : ℝ) / (p : ℝ) -
          Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ)) =
          1467 * Real.log (p : ℝ) * Real.sqrt (p : ℝ) /
            ((p : ℝ) * ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) := by
        field_simp [hppos.ne', hdenom.ne']
        ring
      rw [heq]
      have hlogp : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
        have h := log_le_rpow_div (p : ℝ) (1 / 4) hppos (by norm_num)
        linarith
      have hden_ge : (p : ℝ) * (p : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1467 * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hppos.le
      calc 1467 * Real.log (p : ℝ) * Real.sqrt (p : ℝ) /
              ((p : ℝ) * ((p : ℝ) + 1467 * Real.sqrt (p : ℝ)))
          ≤ 1467 * (4 * (p : ℝ) ^ ((1 : ℝ) / 4)) * Real.sqrt (p : ℝ) / ((p : ℝ) * (p : ℝ)) := by
            apply div_le_div₀ (by positivity) _ (by positivity) hden_ge
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogp (by norm_num)) hsqpos.le
        _ = 1467 * 4 * (1 / (p : ℝ) ^ ((5 : ℝ) / 4)) := by
            rw [Real.sqrt_eq_rpow]
            have h1 : (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 2) =
                (p : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_add hppos]; norm_num
            have h2 : (p : ℝ) * (p : ℝ) = (p : ℝ) ^ ((3 : ℝ) / 4) * (p : ℝ) ^ ((5 : ℝ) / 4) := by
              rw [← Real.rpow_add hppos]
              norm_num
              rw [sq]
            have hp34 : (p : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hppos _).ne'
            have hp54 : (p : ℝ) ^ ((5 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hppos _).ne'
            calc 1467 * (4 * (p : ℝ) ^ ((1 : ℝ) / 4)) * (p : ℝ) ^ ((1 : ℝ) / 2) / ((p : ℝ) * (p : ℝ))
                = 1467 * 4 * ((p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 2)) /
                    ((p : ℝ) * (p : ℝ)) := by ring
              _ = 1467 * 4 * (p : ℝ) ^ ((3 : ℝ) / 4) /
                    ((p : ℝ) ^ ((3 : ℝ) / 4) * (p : ℝ) ^ ((5 : ℝ) / 4)) := by rw [h1, h2]
              _ = 1467 * 4 * (1 / (p : ℝ) ^ ((5 : ℝ) / 4)) := by
                    field_simp [hp34, hp54]
    have hs1 : ∑ p ∈ G,
        (Real.log (p : ℝ) / (p : ℝ) - Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) ≤
        1467 * 4 * ∑ p ∈ G, 1 / (p : ℝ) ^ ((5 : ℝ) / 4) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsumm : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((5 : ℝ) / 4)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hs2 : ∑ p ∈ G, 1 / (p : ℝ) ^ ((5 : ℝ) / 4) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ ((5 : ℝ) / 4) :=
      hsumm.sum_le_tsum G (fun n _ => by positivity)
    dsimp [steTailConst]
    exact le_trans hs1 (mul_le_mul_of_nonneg_left hs2 (by norm_num))
  dsimp [CM] at hall_ge hsmall_le
  linarith

/-- Chebyshev upper bound on `∑_{p ∈ G} log p` for `G ⊆ (Ioc 0 k).filter Nat.Prime`. -/
lemma sum_log_primes_le (k : ℕ) (G : Finset ℕ) (hG : G ⊆ (Finset.Ioc 0 k).filter Nat.Prime) :
    ∑ p ∈ G, Real.log (p : ℝ) ≤ (Real.log 4 + 4) * (k : ℝ) := by
  calc ∑ p ∈ G, Real.log (p : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc 0 k).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hG (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ ∑ n ∈ Finset.Ioc 0 k, ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro n _
        split_ifs with hn
        · rw [ArithmeticFunction.vonMangoldt_apply_prime hn]
        · exact ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (Real.log 4 + 4) * (k : ℝ) := by
        have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k)
        rw [Chebyshev.psi_eq_sum_Icc] at h
        have hfl : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
        rw [hfl] at h
        have hsub : Finset.Ioc 0 k ⊆ Finset.Icc 0 k := fun n hn => by
          rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) h

/-- Sum of `x`-exponents over `WBIdx E`: `∑ bI ≤ 6 * E`. -/
lemma sum_WBIdx_bI_le (E : ℕ) (hE : 1 ≤ E) :
    ∑ j : WBIdx E, bI j ≤ 6 * E := by
  change ∑ j : BasisBIdx (2 * E), bI j ≤ 6 * E
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  simp only [bI, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- Sum of `w`-exponents over `WBIdx E`: `∑ bJ ≤ 6 * E ^ 2`. -/
lemma sum_WBIdx_bJ_le (E : ℕ) (hE : 1 ≤ E) :
    ∑ j : WBIdx E, bJ j ≤ 6 * E ^ 2 := by
  change ∑ j : BasisBIdx (2 * E), bJ j ≤ 6 * E ^ 2
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  simp only [bJ, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hsum : ∀ n : ℕ, ∑ x : Fin n, x.val = n * (n - 1) / 2 := by
    intro n
    rw [Fin.sum_univ_eq_sum_range (fun x => x) n, Finset.sum_range_id]
  rw [hsum, hsum, hsum]
  have h1 : (2 * E - 0 + 1) * (2 * E - 0 + 1 - 1) / 2 = E * (2 * E + 1) := by
    have : (2 * E - 0 + 1) * (2 * E - 0 + 1 - 1) = 2 * (E * (2 * E + 1)) := by
      have ha : 2 * E - 0 + 1 = 2 * E + 1 := by omega
      have hb : 2 * E + 1 - 1 = 2 * E := by omega
      rw [ha, hb]; ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  have h2 : (2 * E - 1 + 1) * (2 * E - 1 + 1 - 1) / 2 = E * (2 * E - 1) := by
    have : (2 * E - 1 + 1) * (2 * E - 1 + 1 - 1) = 2 * (E * (2 * E - 1)) := by
      have ha : 2 * E - 1 + 1 = 2 * E := by omega
      rw [ha]; ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  have h3 : (2 * E - 2 + 1) * (2 * E - 2 + 1 - 1) / 2 = (2 * E - 1) * (E - 1) := by
    have : (2 * E - 2 + 1) * (2 * E - 2 + 1 - 1) = 2 * ((2 * E - 1) * (E - 1)) := by
      have ha : 2 * E - 2 + 1 = 2 * E - 1 := by omega
      have hb : 2 * E - 1 - 1 = 2 * (E - 1) := by omega
      rw [ha, hb]; ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  rw [h1, h2, h3]
  zify [hE, show 1 ≤ 2 * E by omega]
  nlinarith

/-- Product of prime powers for distinct primes divides `n` when each prime power divides `n`. -/
private lemma prod_prime_pow_dvd_nat {G : Finset ℕ} {e : ℕ → ℕ} {n : ℕ}
    (hprime : ∀ p ∈ G, p.Prime) (hdvd : ∀ p ∈ G, p ^ e p ∣ n) :
    (∏ p ∈ G, p ^ e p) ∣ n := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hqP : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact ((Nat.coprime_primes hp hqP).mpr hne).pow (e p) (e q)
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- When `|d| > (1 + 2 H₀) * X^3`, every point `(x, w)` on `x^3 - d w^2 + a x + b = 0`
with `|x| ≤ X` has `w = 0`, so there are at most `3` such points. -/
private lemma card_le_three_of_large_d_trivial (H₀ X : ℝ) (hH₀ : 0 ≤ H₀) (hX : 1 ≤ X)
    (a b d : ℤ) (ha : |(a : ℝ)| ≤ H₀ * X ^ 2) (hb : |(b : ℝ)| ≤ H₀ * X ^ 3)
    (hd_huge : (1 + 2 * H₀) * X ^ 3 < |(d : ℝ)|)
    (S : Finset (ℤ × ℤ))
    (hF : ∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0)
    (hx : ∀ q ∈ S, |(q.1 : ℝ)| ≤ X) :
    S.card ≤ 3 := by
  have hd : d ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, abs_zero] at hd_huge
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    have : 0 < (1 + 2 * H₀) * X ^ 3 := by positivity
    linarith
  have hw0 : ∀ q ∈ S, q.2 = 0 := by
    intro q hq
    have hw := abs_w_le_of_curve H₀ X hH₀ hX a b d q.1 q.2 ha hb hd (hF q hq) (hx q hq)
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    have hlt : |(q.2 : ℝ)| < 1 := by
      refine lt_of_le_of_lt hw ?_
      rw [div_lt_one (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr hd)))]
      have hsq : (Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2)) ^ 2 <
          (Real.sqrt |(d : ℝ)|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (abs_nonneg _),
          ← Real.rpow_natCast (X ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]
        norm_num
        exact hd_huge
      nlinarith [Real.sqrt_nonneg |(d : ℝ)|, Real.sqrt_nonneg (1 + 2 * H₀),
        Real.rpow_nonneg hXpos.le ((3 : ℝ) / 2)]
    have habs_lt : |q.2| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp habs_lt
  -- Map `S` injectively into the roots of `X^3 + a X + b : Polynomial ℚ`.
  let g : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)
  have hgdeg : g.natDegree = 3 := cubic_natDegree (a : ℚ) (b : ℚ)
  have hgne : g ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hgdeg; omega
  have hinj : Set.InjOn (fun q : ℤ × ℤ => (q.1 : ℚ)) (S : Set (ℤ × ℤ)) := by
    intro q1 hq1 q2 hq2 heq
    have h1 : q1.1 = q2.1 := Int.cast_injective heq
    have h2 : q1.2 = q2.2 := by rw [hw0 q1 hq1, hw0 q2 hq2]
    exact Prod.ext h1 h2
  have hsub : S.image (fun q : ℤ × ℤ => (q.1 : ℚ)) ⊆ g.roots.toFinset := by
    intro r hr
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hgne, Polynomial.IsRoot]
    have hqF := hF q hqS
    rw [hw0 q hqS] at hqF
    simp only [g, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    have hqZ : q.1 ^ 3 + a * q.1 + b = 0 := by linarith
    exact_mod_cast hqZ
  calc S.card = (S.image (fun q : ℤ × ℤ => (q.1 : ℚ))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ = 3 := hgdeg

/-- Abstract constant for the Mertens-Stepanov lower bound (kept opaque to `whnf`). -/
private def steMertensConst : ℝ :=
  3 * (Real.log 4 + 6 + CCDN.Mertens.E₁) + Real.log 2187 + steTailConst + 1

/-- **Unconditional log-free weighted-basis bucket bound for ALL nonzero `d ∈ ℤ`.**
Wires `M3SmallDBucket.WeightedBasisAndResultant`, `M2PlanarBucketUncond.SymmetricHensel`,
`CCDN.Determinant.BlockDeterminant`, `CCDN.plane_finite_field_card_bound`, and `CCDN.Mertens`
to prove
`N_d(X) ≤ C(H₀) * (1 + log |d|) * (X^(1/2) / |d|^(1/6) + X^(1/3))`
without any `log X` factor. -/
theorem bucket_card_le_weighted (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
        d ≠ 0 →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤
          C * (1 + Real.log |(d : ℝ)|) *
            (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) := by
  set C_st : ℝ := steMertensConst with hC_st_def
  set C_abs : ℝ := C_st + 2 * (Real.log 4 + 4) + 3 with hC_abs_def
  set C_coef : ℝ := 1 with hC_coef_def
  have hC_coef1 : 1 ≤ C_coef := by
    rw [hC_coef_def]
  set K₀ : ℝ := Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) * C_coef + 1 with hK₀_def
  have hK₀1 : 1 ≤ K₀ := by
    rw [hK₀_def]
    have h1 : 0 ≤ Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) * C_coef :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    linarith
  set C_out : ℝ := 24 * K₀ + 62 with hC_out_def
  refine ⟨C_out, by linarith, ?_⟩
  intro X a b d S hX ha hb hd hF hx
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have hdpos : 0 < |(d : ℝ)| := lt_of_lt_of_le zero_lt_one hd_ge1
  have hlogd0 : 0 ≤ Real.log |(d : ℝ)| := Real.log_nonneg hd_ge1
  have hX13_ge1 : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 3) := Real.one_le_rpow hX (by norm_num)
  -- Case 1: `|d| > (1 + 2 H₀) * X^3`, so `S.card ≤ 3`.
  by_cases hd_huge : (1 + 2 * H₀) * X ^ 3 < |(d : ℝ)|
  · have h3 : S.card ≤ 3 :=
      card_le_three_of_large_d_trivial H₀ X hH₀ hX a b d ha hb hd_huge S hF hx
    have h3R : (S.card : ℝ) ≤ 3 := by exact_mod_cast h3
    have hge1 : 1 ≤ (1 + Real.log |(d : ℝ)|) *
        (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 + Real.log |(d : ℝ)|) *
              (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) :=
            mul_le_mul (by linarith) (by linarith [div_nonneg (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2)) (Real.rpow_nonneg hdpos.le ((1 : ℝ) / 6))]) (by norm_num) (by linarith)
    have hCout3 : 3 ≤ C_out := by linarith
    nlinarith
  -- Case 2: `|(d : ℝ)| ≤ (1 + 2 H₀) * X^3`.
  push Not at hd_huge
  let W : ℝ := Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) / Real.sqrt |(d : ℝ)|
  have hW1 : 1 ≤ W := by
    dsimp [W]
    rw [one_le_div (Real.sqrt_pos.mpr hdpos)]
    have hsq : (Real.sqrt |(d : ℝ)|) ^ 2 ≤ (Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [Real.sq_sqrt hdpos.le, mul_pow, Real.sq_sqrt (by linarith),
        ← Real.rpow_natCast (X ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]
      norm_num
      exact hd_huge
    have hnnR : 0 ≤ Real.sqrt (1 + 2 * H₀) * X ^ ((3 : ℝ) / 2) := by positivity
    nlinarith [Real.sqrt_nonneg |(d : ℝ)|, hnnR]
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  set target : ℝ := K₀ * (1 + Real.log |(d : ℝ)|) *
    (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) with htarget_def
  have htarget_ge1 : 1 ≤ target := by
    rw [htarget_def]
    have h1 : 1 ≤ K₀ * (1 + Real.log |(d : ℝ)|) := by nlinarith
    have h2 : 1 ≤ X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3) := by
      linarith [div_nonneg (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2))
        (Real.rpow_nonneg hdpos.le ((1 : ℝ) / 6))]
    nlinarith
  let E : ℕ := Nat.ceil target + 1
  have hE1 : 1 ≤ E := by omega
  have hE_gt : target < (E : ℝ) := by
    have hle : target ≤ (Nat.ceil target : ℝ) := Nat.le_ceil target
    have hcast : (E : ℝ) = (Nat.ceil target : ℝ) + 1 := by simp [E]
    linarith
  have hE_le : (E : ℝ) ≤ target + 2 := by
    have hlt : (Nat.ceil target : ℝ) < target + 1 := Nat.ceil_lt_add_one (by linarith)
    have hcast : (E : ℝ) = (Nat.ceil target : ℝ) + 1 := by simp [E]
    linarith
  -- Show `S.card ≤ 2 * (2 * (3 * (2 * E) + 2) + 3) = 24 * E + 14`.
  suffices hS_le : S.card ≤ 2 * (2 * (3 * (2 * E) + 2) + 3) by
    have hSR : (S.card : ℝ) ≤ 24 * (E : ℝ) + 14 := by
      have : S.card ≤ 24 * E + 14 := by omega
      exact_mod_cast this
    have hfac1 : 1 ≤ (1 + Real.log |(d : ℝ)|) *
        (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) := by
      have h2 : 1 ≤ X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3) := by
        linarith [div_nonneg (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2))
          (Real.rpow_nonneg hdpos.le ((1 : ℝ) / 6))]
      nlinarith
    calc (S.card : ℝ)
        ≤ 24 * (E : ℝ) + 14 := hSR
      _ ≤ 24 * (target + 2) + 14 := by linarith
      _ = 24 * target + 62 := by ring
      _ ≤ 24 * target + 62 * ((1 + Real.log |(d : ℝ)|) *
            (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3))) := by linarith
      _ = C_out * (1 + Real.log |(d : ℝ)|) *
            (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) := by
            rw [hC_out_def, htarget_def]; ring
  -- Proof by contradiction: suppose `2 * (2 * (3 * (2 * E) + 2) + 3) < S.card`.
  by_contra hbig
  push Not at hbig
  obtain ⟨r, _, hdet_ne_Q⟩ := exists_nonzero_minor_of_card_gt E hE1 a b d hd S hF hbig
  set k : ℕ := 6 * E
  have hk_card : Fintype.card (WBIdx E) = k := card_WBIdx E hE1
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let Mint : Matrix (WBIdx E) (WBIdx E) ℤ :=
    Matrix.of (fun i j => (r i).1.1 ^ bI j * (r i).1.2 ^ bJ j)
  let Mrat : Matrix (WBIdx E) (WBIdx E) ℚ :=
    Matrix.of (fun i j => ((r i).1.1 : ℚ) ^ bI j * ((r i).1.2 : ℚ) ^ bJ j)
  have hcast_det : Mrat.det = (Mint.det : ℚ) := by
    have h := ((Int.castRingHom ℚ).map_det Mint).symm
    have hmap : (Int.castRingHom ℚ).mapMatrix Mint = Mrat := by
      ext i j; simp [Mint, Mrat, Int.cast_pow]
    rwa [hmap] at h
  have hdet_ne_Z : Mint.det ≠ 0 := by
    intro h0; apply hdet_ne_Q; change Mrat.det = 0; rw [hcast_det, h0]; simp
  set D : ℕ := Mint.det.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hdet_ne_Z
  have hD_R : (D : ℝ) = |(Mint.det : ℝ)| := by
    dsimp [D]
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have hdet_upper : (D : ℝ) ≤ (k.factorial : ℝ) * (X ^ (∑ j : WBIdx E, bI j) * W ^ (∑ j : WBIdx E, bJ j)) := by
    rw [hD_R]
    let Mreal : Matrix (WBIdx E) (WBIdx E) ℝ :=
      Matrix.of (fun i j => ((r i).1.1 : ℝ) ^ bI j * ((r i).1.2 : ℝ) ^ bJ j)
    have hcastR : Mreal.det = (Mint.det : ℝ) := by
      have h := ((Int.castRingHom ℝ).map_det Mint).symm
      have hmap : (Int.castRingHom ℝ).mapMatrix Mint = Mreal := by
        ext i j; simp [Mint, Mreal, Int.cast_pow]
      rwa [hmap] at h
    rw [← hcastR, Matrix.det_apply']
    calc |∑ σ : Equiv.Perm (WBIdx E), ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ i, Mreal (σ i) i|
        ≤ ∑ σ : Equiv.Perm (WBIdx E), |((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ i, Mreal (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (WBIdx E), ∏ i, |Mreal (σ i) i| := by
          apply Finset.sum_congr rfl; intro σ _
          rw [abs_mul, Finset.abs_prod]
          have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℝ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
          rw [hs, one_mul]
      _ ≤ ∑ _σ : Equiv.Perm (WBIdx E), ∏ j : WBIdx E, (X ^ bI j * W ^ bJ j) := by
          apply Finset.sum_le_sum; intro σ _
          apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro j _
          simp only [Mreal, Matrix.of_apply, abs_mul, abs_pow]
          have hx_i := hx (r (σ j)).1 (r (σ j)).2
          have hw_i := abs_w_le_of_curve H₀ X hH₀ hX a b d (r (σ j)).1.1 (r (σ j)).1.2
            ha hb hd (hF (r (σ j)).1 (r (σ j)).2) hx_i
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx_i _)
            (pow_le_pow_left₀ (abs_nonneg _) hw_i _)
            (pow_nonneg (abs_nonneg _) _) (pow_nonneg hXpos.le _)
      _ = (k.factorial : ℝ) * (X ^ (∑ j : WBIdx E, bI j) * W ^ (∑ j : WBIdx E, bJ j)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, hk_card, nsmul_eq_mul,
            Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hlogD_upper : Real.log (D : ℝ) ≤
      (k : ℝ) * Real.log (k : ℝ) + (6 * (E : ℝ)) * Real.log X +
        (6 * (E : ℝ) ^ 2) * Real.log W := by
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h1 := Real.log_le_log hDposR hdet_upper
    rw [Real.log_mul hfac_pos.ne' (by positivity),
      Real.log_mul (pow_pos hXpos _).ne' (pow_pos hWpos _).ne',
      Real.log_pow, Real.log_pow] at h1
    have hfac_le : Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
      have hfk : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      calc Real.log (k.factorial : ℝ) ≤ Real.log ((k : ℝ) ^ k) := Real.log_le_log hfac_pos hfk
        _ = (k : ℝ) * Real.log (k : ℝ) := Real.log_pow (k : ℝ) k
    have hbI : ((∑ j : WBIdx E, bI j : ℕ) : ℝ) ≤ 6 * (E : ℝ) := by
      exact_mod_cast sum_WBIdx_bI_le E hE1
    have hbJ : ((∑ j : WBIdx E, bJ j : ℕ) : ℝ) ≤ 6 * (E : ℝ) ^ 2 := by
      exact_mod_cast sum_WBIdx_bJ_le E hE1
    have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX
    have hlogW0 : 0 ≤ Real.log W := Real.log_nonneg hW1
    have htermI := mul_le_mul_of_nonneg_right hbI hlogX0
    have htermJ := mul_le_mul_of_nonneg_right hbJ hlogW0
    linarith
  -- **Lower bound on `log D`** via multi-prime block determinant divisibility.
  let Bbad : ℕ := d.natAbs
  have hBbad1 : 1 ≤ Bbad := Int.natAbs_pos.mpr hd
  have hBbad_cast : (Bbad : ℝ) = |(d : ℝ)| := by
    dsimp [Bbad]
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  let G : Finset ℕ := (Finset.Ioc 2187 k).filter (fun p => p.Prime ∧ ¬ p ∣ Bbad)
  have hgood_dvd : ∀ p ∈ G, ∃ e : ℕ,
      p ^ e ∣ D ∧
      (k : ℝ) ^ 2 / (2 * ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) - (k : ℝ) ≤ (e : ℝ) := by
    intro p hpG
    obtain ⟨hpIoc, hpP, hpB⟩ := Finset.mem_filter.mp hpG
    have hp_gt : 2187 < p := (Finset.mem_Ioc.mp hpIoc).1
    have : NeZero p := ⟨hpP.ne_zero⟩
    have hpdZ : ¬ (p : ℤ) ∣ d := fun h =>
      hpB ((Int.natCast_dvd (m := p) (n := d)).mp h)
    obtain ⟨e, he_dvd, he_ge⟩ :=
      det_WBIdx_singular_dvd p hpP hp_gt a b d E hE1 hpdZ (fun i => (r i).1)
        (fun i => hF (r i).1 (r i).2)
    have he_nat : p ^ e ∣ D := by
      have h1 : ((p ^ e : ℕ) : ℤ) ∣ Mint.det := by simpa [Mint] using he_dvd
      exact (Int.natCast_dvd (m := p ^ e) (n := Mint.det)).mp h1
    have hkR : (k : ℝ) = 6 * (E : ℝ) := by dsimp [k]; push_cast; ring
    exact ⟨e, he_nat, by simpa [hkR] using he_ge⟩
  choose e_fn he_fn using hgood_dvd
  let e : ℕ → ℕ := fun p => if hp : p ∈ G then e_fn p hp else 0
  have hprod_dvd : (∏ p ∈ G, p ^ e p) ∣ D :=
    prod_prime_pow_dvd_nat (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => by simp only [e, hp, ↓reduceDIte]; exact (he_fn p hp).1)
  have hprod_le : (∏ p ∈ G, p ^ e p) ≤ D := Nat.le_of_dvd hD_pos hprod_dvd
  have hlogD_lower : ∑ p ∈ G, (e p : ℝ) * Real.log (p : ℝ) ≤ Real.log (D : ℝ) := by
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ G, p ^ e p : ℕ) : ℝ) := by
      have h1 : 0 < ∏ p ∈ G, p ^ e p :=
        Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _)
      exact_mod_cast h1
    have heq : ∑ p ∈ G, (e p : ℝ) * Real.log (p : ℝ) =
        Real.log ((∏ p ∈ G, p ^ e p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      · apply Finset.sum_congr rfl; intro p _; rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        exact_mod_cast (pow_ne_zero (e p) (Finset.mem_filter.mp hp).2.1.ne_zero)
    rw [heq]
    exact Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
  have hsum_e_ge :
      (k : ℝ) ^ 2 / 2 *
        (∑ p ∈ G, Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) -
      (k : ℝ) * (∑ p ∈ G, Real.log (p : ℝ)) ≤
      ∑ p ∈ G, (e p : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h1 := (he_fn p hp).2
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hmul := mul_le_mul_of_nonneg_right h1 hlogp
    have hden_ne : (p : ℝ) + 1467 * Real.sqrt (p : ℝ) ≠ 0 := by
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
      positivity
    simp only [e, hp, ↓reduceDIte]
    have halg : ((k : ℝ) ^ 2 / (2 * ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) - (k : ℝ)) *
        Real.log (p : ℝ) =
      (k : ℝ) ^ 2 / 2 * (Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) -
        (k : ℝ) * Real.log (p : ℝ) := by
      field_simp [hden_ne]
    linarith
  have hst : Real.log (k : ℝ) - C_st - Real.log (1 + Real.log (Bbad : ℝ)) ≤
      ∑ p ∈ G, Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ)) := by
    rw [hC_st_def, steMertensConst]
    exact sum_log_div_stepanov_ge k Bbad hk1 hBbad1
  have hcheb : ∑ p ∈ G, Real.log (p : ℝ) ≤ (Real.log 4 + 4) * (k : ℝ) :=
    sum_log_primes_le k G (fun p hp => by
      obtain ⟨hIoc, hpP, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hIoc).1; omega,
        (Finset.mem_Ioc.mp hIoc).2⟩, hpP⟩)
  -- Combine lower and upper bounds on `Real.log D`, then divide by `9 * E^2 = k^2 / 4`.
  have hcomb :
      (k : ℝ) ^ 2 / 2 * (Real.log (k : ℝ) - C_st - Real.log (1 + Real.log (Bbad : ℝ))) -
      (k : ℝ) * ((Real.log 4 + 4) * (k : ℝ)) ≤
      (k : ℝ) * Real.log (k : ℝ) + (6 * (E : ℝ)) * Real.log X +
        (6 * (E : ℝ) ^ 2) * Real.log W := by
    have h1 : (k : ℝ) ^ 2 / 2 * (Real.log (k : ℝ) - C_st - Real.log (1 + Real.log (Bbad : ℝ))) ≤
        (k : ℝ) ^ 2 / 2 * (∑ p ∈ G, Real.log (p : ℝ) / ((p : ℝ) + 1467 * Real.sqrt (p : ℝ))) :=
      mul_le_mul_of_nonneg_left hst (by positivity)
    have h2 : (k : ℝ) * (∑ p ∈ G, Real.log (p : ℝ)) ≤
        (k : ℝ) * ((Real.log 4 + 4) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hcheb (by positivity)
    linarith
  -- Expand `log W = (1/2) log(1 + 2 H₀) + (3/2) log X - (1/2) log |d|`.
  have hlogW_eq : Real.log W =
      (1 / 2 : ℝ) * Real.log (1 + 2 * H₀) + (3 / 2 : ℝ) * Real.log X -
        (1 / 2 : ℝ) * Real.log |(d : ℝ)| := by
    dsimp [W]
    rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hdpos).ne',
      Real.log_mul (Real.sqrt_pos.mpr (by linarith)).ne' (Real.rpow_pos_of_pos hXpos _).ne',
      Real.log_sqrt (by linarith), Real.log_sqrt hdpos.le, Real.log_rpow hXpos]
    ring
  -- Bound the two `O(1/E)` error terms:
  -- `(k * log k) / (9 E^2) ≤ 4` and `(6 E * log X) / (9 E^2) ≤ 2`.
  have hk_eqR : (k : ℝ) = 6 * (E : ℝ) := by dsimp [k]; push_cast; ring
  have herr_k : (k : ℝ) * Real.log (k : ℝ) ≤ 4 * (9 * (E : ℝ) ^ 2) := by
    have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hk_pos; linarith only [h]
    have h1 : (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hlogk hk_pos.le
    calc (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := h1
      _ = 4 * (9 * (E : ℝ) ^ 2) := by rw [hk_eqR]; ring
  have herr_X : 6 * (E : ℝ) * Real.log X ≤ 2 * (9 * (E : ℝ) ^ 2) := by
    have hE_ge_X13 : X ^ ((1 : ℝ) / 3) ≤ (E : ℝ) := by
      have h1 : X ^ ((1 : ℝ) / 3) ≤ target := by
        rw [htarget_def]
        have hK1 : 1 ≤ K₀ * (1 + Real.log |(d : ℝ)|) := by nlinarith only [hK₀1, hlogd0]
        have hdiv0 : 0 ≤ X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) := by positivity
        nlinarith only [hK1, hdiv0, hX13_ge1]
      linarith only [h1, hE_gt]
    have hlogX_le : Real.log X ≤ 3 * (E : ℝ) := by
      have h := log_le_rpow_div X (1 / 3) hXpos (by norm_num)
      linarith only [h, hE_ge_X13]
    have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    nlinarith only [hlogX_le, hE0]
  -- Divide `hcomb` by `9 * E^2 > 0` to get the `2 * log k` bound.
  have h9E2_pos : 0 < 9 * (E : ℝ) ^ 2 := by positivity
  have h2logk : 2 * Real.log (k : ℝ) ≤
      Real.log X - (1 / 3 : ℝ) * Real.log |(d : ℝ)| +
        2 * Real.log (1 + Real.log (Bbad : ℝ)) +
        (1 / 3 : ℝ) * Real.log (1 + 2 * H₀) + 2 * C_abs := by
    rw [hlogW_eq] at hcomb
    have hk2 : (k : ℝ) ^ 2 = 36 * (E : ℝ) ^ 2 := by rw [hk_eqR]; ring
    have hscaled :
        (9 * (E : ℝ) ^ 2) * (2 * Real.log (k : ℝ)) ≤
        (9 * (E : ℝ) ^ 2) * (Real.log X - (1 / 3 : ℝ) * Real.log |(d : ℝ)| +
          2 * Real.log (1 + Real.log (Bbad : ℝ)) +
          (1 / 3 : ℝ) * Real.log (1 + 2 * H₀) + 2 * C_abs) := by
      have hcomb' :
          18 * (E : ℝ) ^ 2 * (Real.log (k : ℝ) - C_st - Real.log (1 + Real.log (Bbad : ℝ))) -
          36 * (E : ℝ) ^ 2 * (Real.log 4 + 4) ≤
          4 * (9 * (E : ℝ) ^ 2) + 2 * (9 * (E : ℝ) ^ 2) +
          6 * (E : ℝ) ^ 2 * ((1 / 2 : ℝ) * Real.log (1 + 2 * H₀) +
            (3 / 2 : ℝ) * Real.log X - (1 / 2 : ℝ) * Real.log |(d : ℝ)|) := by
        have hkk : (k : ℝ) * ((Real.log 4 + 4) * (k : ℝ)) =
            36 * (E : ℝ) ^ 2 * (Real.log 4 + 4) := by rw [hk_eqR]; ring
        have hk2' : (k : ℝ) ^ 2 / 2 = 18 * (E : ℝ) ^ 2 := by rw [hk2]; ring
        rw [hk2', hkk] at hcomb
        linarith
      linarith only [hcomb', hC_abs_def]
    exact le_of_mul_le_mul_left hscaled h9E2_pos
  have h1logB : 1 + Real.log (Bbad : ℝ) ≤ C_coef * (1 + Real.log |(d : ℝ)|) := by
    simp [hC_coef_def, hBbad_cast]
  -- Exponentiate `log k` to contradict `k = 6 E > target`.
  have hlogk_le : Real.log (k : ℝ) ≤
      (1 / 2 : ℝ) * Real.log X - (1 / 6 : ℝ) * Real.log |(d : ℝ)| +
        Real.log (1 + Real.log (Bbad : ℝ)) +
        (1 / 6 : ℝ) * Real.log (1 + 2 * H₀) + C_abs := by linarith only [h2logk]
  have hk_le : (k : ℝ) ≤
      Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) *
        (1 + Real.log (Bbad : ℝ)) *
        (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) := by
    have h1 := Real.exp_le_exp.mpr hlogk_le
    rw [Real.exp_log hk_pos] at h1
    have hBpos : 0 < 1 + Real.log (Bbad : ℝ) := by
      have h1B : (1 : ℝ) ≤ (Bbad : ℝ) := by exact_mod_cast hBbad1
      have hlogB0 : 0 ≤ Real.log (Bbad : ℝ) := Real.log_nonneg h1B
      linarith only [hlogB0]
    have hrhs : Real.exp ((1 / 2 : ℝ) * Real.log X - (1 / 6 : ℝ) * Real.log |(d : ℝ)| +
        Real.log (1 + Real.log (Bbad : ℝ)) +
        (1 / 6 : ℝ) * Real.log (1 + 2 * H₀) + C_abs) =
        Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) *
          (1 + Real.log (Bbad : ℝ)) *
          (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) := by
      have hsplit : (1 / 2 : ℝ) * Real.log X - (1 / 6 : ℝ) * Real.log |(d : ℝ)| +
          Real.log (1 + Real.log (Bbad : ℝ)) +
          (1 / 6 : ℝ) * Real.log (1 + 2 * H₀) + C_abs =
          (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) +
          Real.log (1 + Real.log (Bbad : ℝ)) +
          ((1 / 2 : ℝ) * Real.log X - (1 / 6 : ℝ) * Real.log |(d : ℝ)|) := by ring
      rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_log hBpos, Real.exp_sub,
        Real.rpow_def_of_pos hXpos, Real.rpow_def_of_pos hdpos, mul_comm (Real.log X),
        mul_comm (Real.log |(d : ℝ)|)]
    rwa [hrhs] at h1
  have hk_le_target : (k : ℝ) ≤ target := by
    have h1 : Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) *
        (1 + Real.log (Bbad : ℝ)) ≤ K₀ * (1 + Real.log |(d : ℝ)|) := by
      calc Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) * (1 + Real.log (Bbad : ℝ))
          ≤ Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) *
              (C_coef * (1 + Real.log |(d : ℝ)|)) :=
            mul_le_mul_of_nonneg_left h1logB (Real.exp_pos _).le
        _ = (Real.exp (C_abs + (1 / 6 : ℝ) * Real.log (1 + 2 * H₀)) * C_coef) *
              (1 + Real.log |(d : ℝ)|) := by ring
        _ ≤ K₀ * (1 + Real.log |(d : ℝ)|) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith only [hlogd0])
            linarith only [hK₀_def]
    have h2 : (k : ℝ) ≤ K₀ * (1 + Real.log |(d : ℝ)|) *
        (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) :=
      le_trans hk_le (mul_le_mul_of_nonneg_right h1 (by positivity))
    have hX13_0 : 0 ≤ X ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hXpos.le _
    rw [htarget_def]
    exact le_trans h2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hX13_0)
      (mul_nonneg (by linarith only [hK₀1]) (by linarith only [hlogd0])))
  -- Contradiction: `target < E ≤ 6 E = k ≤ target`.
  have hE_le_k : (E : ℝ) ≤ (k : ℝ) := by
    have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    linarith only [hk_eqR, hE0]
  linarith only [hE_gt, hE_le_k, hk_le_target]

/-- **Unconditional small-`|d|` bucket bound (`|d| ≤ (log(2X))^6`) removing the `log X` factor.**
Uniformly `N_d(X) ≤ C'(H₀) * √X` for all nonzero `d` with `|d| ≤ (log(2X))^6`. -/
theorem bucket_card_le_small_d_sqrt (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
        d ≠ 0 →
        |(d : ℝ)| ≤ (Real.log (2 * X)) ^ 6 →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C * X ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, hw⟩ := bucket_card_le_weighted H₀ hH₀
  refine ⟨C * (7 + 1 + 36 * (2 : ℝ) ^ ((1 : ℝ) / 6)), by positivity, ?_⟩
  intro X a b d S hX ha hb hd hd_le hF hx
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have hdpos : 0 < |(d : ℝ)| := lt_of_lt_of_le zero_lt_one hd_ge1
  have hbase := hw X a b d S hX ha hb hd hF hx
  -- `(1 + log |d|) / |d|^(1/6) ≤ 7`.
  have h1 : (1 + Real.log |(d : ℝ)|) / |(d : ℝ)| ^ ((1 : ℝ) / 6) ≤ 7 := by
    have hlogd : Real.log |(d : ℝ)| ≤ 6 * |(d : ℝ)| ^ ((1 : ℝ) / 6) := by
      have h := log_le_rpow_div |(d : ℝ)| (1 / 6) hdpos (by norm_num)
      linarith
    have hd6_ge1 : 1 ≤ |(d : ℝ)| ^ ((1 : ℝ) / 6) := Real.one_le_rpow hd_ge1 (by norm_num)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hdpos _)]
    linarith
  -- `(1 + log |d|) * X^(1/3) ≤ (1 + 36 * 2^(1/6)) * X^(1/2)`.
  have h2 : (1 + Real.log |(d : ℝ)|) * X ^ ((1 : ℝ) / 3) ≤
      (1 + 36 * (2 : ℝ) ^ ((1 : ℝ) / 6)) * X ^ ((1 : ℝ) / 2) := by
    have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
    have hlogd_le : Real.log |(d : ℝ)| ≤ 6 * Real.log (2 * X) := by
      have ha1 : Real.log |(d : ℝ)| ≤ Real.log ((Real.log (2 * X)) ^ 6) :=
        Real.log_le_log hdpos hd_le
      rw [Real.log_pow] at ha1
      push_cast at ha1
      have ha2 : Real.log (Real.log (2 * X)) ≤ Real.log (2 * X) := by
        have h := Real.log_le_sub_one_of_pos hlog2X_pos; linarith
      linarith
    have hlog2X_le : Real.log (2 * X) ≤ 6 * (2 * X) ^ ((1 : ℝ) / 6) := by
      have h := log_le_rpow_div (2 * X) (1 / 6) (by linarith) (by norm_num)
      linarith
    have hX13_le_12 : X ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have hXprod : X ^ ((1 : ℝ) / 3) * (2 * X) ^ ((1 : ℝ) / 6) =
        (2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) hXpos.le]
      calc X ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 6))
          = (2 : ℝ) ^ ((1 : ℝ) / 6) * (X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 6)) := by ring
        _ = (2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hXpos]; norm_num
    have hlogdX : Real.log |(d : ℝ)| * X ^ ((1 : ℝ) / 3) ≤
        36 * (2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 2) := by
      calc Real.log |(d : ℝ)| * X ^ ((1 : ℝ) / 3)
          ≤ (6 * (6 * (2 * X) ^ ((1 : ℝ) / 6))) * X ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hXpos.le _)
        _ = 36 * (X ^ ((1 : ℝ) / 3) * (2 * X) ^ ((1 : ℝ) / 6)) := by ring
        _ = 36 * (2 : ℝ) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 2) := by rw [hXprod]; ring
    linarith
  have hterm1 : (1 + Real.log |(d : ℝ)|) * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) ≤
      7 * X ^ ((1 : ℝ) / 2) := by
    calc (1 + Real.log |(d : ℝ)|) * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6))
        = ((1 + Real.log |(d : ℝ)|) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) * X ^ ((1 : ℝ) / 2) := by ring
      _ ≤ 7 * X ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hXpos.le _)
  calc (S.card : ℝ)
      ≤ C * (1 + Real.log |(d : ℝ)|) *
          (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) + X ^ ((1 : ℝ) / 3)) := hbase
    _ = C * ((1 + Real.log |(d : ℝ)|) * (X ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)) +
          (1 + Real.log |(d : ℝ)|) * X ^ ((1 : ℝ) / 3)) := by ring
    _ ≤ C * (7 * X ^ ((1 : ℝ) / 2) + (1 + 36 * (2 : ℝ) ^ ((1 : ℝ) / 6)) * X ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 h2) hC.le
    _ = (C * (7 + 1 + 36 * (2 : ℝ) ^ ((1 : ℝ) / 6))) * X ^ ((1 : ℝ) / 2) := by ring

/-! ## Section 3: Unified unconditional `lem_bucket_unconditional` -/

/-- **Unified unconditional squareclass bucket bound (`lem:bucket`).**
Combines the small-`|d|` multi-prime weighted-basis bound (`|d| ≤ (log(2X))^6`) and the
large-`|d|` CCDN bound (`|d| ≥ (log(2X))^6`) uniformly across all nonzero `d ∈ ℤ`. -/
theorem lem_bucket_unconditional (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
        d ≠ 0 →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C * X ^ ((1 : ℝ) / 2) := by
  obtain ⟨C_sm, hC_sm, hsm⟩ := bucket_card_le_small_d_sqrt H₀ hH₀
  obtain ⟨C_lg, hC_lg, hlg⟩ := bucket_card_le_large_d_sqrt H₀ hH₀
  refine ⟨max C_sm C_lg, lt_of_lt_of_le hC_sm (le_max_left _ _), ?_⟩
  intro X a b d S hX ha hb hd hF hx
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  rcases le_total |(d : ℝ)| ((Real.log (2 * X)) ^ 6) with hle | hge
  · exact le_trans (hsm X a b d S hX ha hb hd hle hF hx)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hXpos.le _))
  · exact le_trans (hlg X a b d S hX ha hb hd hge hF hx)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hXpos.le _))

/-- **Combined unconditional bucket theorem:** supplies both `C₁ > 0` for the uniform `√X` bound
(all `d ≠ 0`) and `C₂ > 0` for the `δ = 1/48` saving (`|d| > X^(1/4)`). -/
theorem lem_bucket_scaled_combined (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
        d ≠ 0 →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C₁ * X ^ ((1 : ℝ) / 2)) ∧
      (∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
        X ^ ((1 : ℝ) / 4) < |(d : ℝ)| →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C₂ * X ^ ((23 : ℝ) / 48)) := by
  obtain ⟨C₁, hC₁, h1⟩ := lem_bucket_unconditional H₀ hH₀
  obtain ⟨C₂, hC₂, h2⟩ := bucket_card_le_large_d_saving H₀ hH₀
  exact ⟨C₁, C₂, hC₁, hC₂, h1, h2⟩


/-! ## Section 4: Squareclass-bucket weights -/

/-- The total squareclass-bucket weight is at most the number of `1 ≤ x ≤ X`. -/
lemma sum_bucketWeight_le (a b : ℤ) (X : ℕ) :
    ∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
      M2SizeVarianceModel.bucketWeight a b X d ≤ X := by
  classical
  let I : Finset ℤ := Finset.Icc (1 : ℤ) (X : ℤ)
  let f : ℤ → ℤ := fun x =>
    M2SizeVarianceModel.squarefreeCore (M2SizeVarianceModel.curvePoly a b x)
  have hfun : ∀ d : ℤ,
      M2SizeVarianceModel.bucketWeight a b X d = (I.filter (fun x => f x = d)).card := by
    intro d; rfl
  have hfib : ∑ d ∈ I.image f, (I.filter (fun x => f x = d)).card = I.card :=
    (Finset.card_eq_sum_card_image f I).symm
  have hcard : I.card = X := by
    simp [I, Int.card_Icc]
  have hsub : M2SizeVarianceModel.bucketSupport a b X ⊆ I.image f := by
    intro d hd
    simp only [M2SizeVarianceModel.bucketSupport, Finset.mem_erase] at hd
    simpa [I, f] using hd.2
  have hle : ∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
      M2SizeVarianceModel.bucketWeight a b X d ≤
      ∑ d ∈ I.image f, (I.filter (fun x => f x = d)).card := by
    simp only [hfun]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  calc ∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
        M2SizeVarianceModel.bucketWeight a b X d
      ≤ ∑ d ∈ I.image f, (I.filter (fun x => f x = d)).card := hle
    _ = I.card := hfib
    _ = X := hcard

/-- Every bucket weight is at most `C₁ √X`, directly from the unified `√X` bucket bound. -/
theorem bucketWeight_le_sqrt (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (X : ℕ) (a b d : ℤ), 1 ≤ X →
        |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 → |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 → d ≠ 0 →
        (M2SizeVarianceModel.bucketWeight a b X d : ℝ) ≤ C₁ * (X : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, hw⟩ := lem_bucket_unconditional H₀ hH₀
  refine ⟨C, hC, ?_⟩
  intro X a b d hX ha hb hd
  let S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun x =>
      M2SizeVarianceModel.squarefreeCore (M2SizeVarianceModel.curvePoly a b x) = d)).image
      (fun x => (x, M2SizeVarianceModel.squareRoot (M2SizeVarianceModel.curvePoly a b x)))
  have hS_card : S.card = M2SizeVarianceModel.bucketWeight a b X d := by
    rw [M2SizeVarianceModel.bucketWeight]
    dsimp [S]
    rw [Finset.card_image_of_injective]
    intro x1 x2 h
    exact (Prod.ext_iff.mp h).1
  have hS_curve : ∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0 := by
    intro q hq
    dsimp [S] at hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hxcore⟩ := Finset.mem_filter.mp hx
    have hspec := (M2SizeVarianceModel.squareRoot_sq_mul_squarefreeCore
      (M2SizeVarianceModel.curvePoly a b x)).1
    rw [hxcore] at hspec
    have hcurve : M2SizeVarianceModel.curvePoly a b x =
        M2SizeVarianceModel.squareRoot (M2SizeVarianceModel.curvePoly a b x) ^ 2 * d :=
      hspec.symm
    rw [mul_comm] at hcurve
    dsimp [M2SizeVarianceModel.curvePoly] at hcurve
    dsimp [M2SizeVarianceModel.curvePoly]
    linear_combination hcurve
  have hS_xs : ∀ q ∈ S, |(q.1 : ℝ)| ≤ (X : ℝ) := by
    intro q hq
    dsimp [S] at hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hxIcc, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxX⟩ := Finset.mem_Icc.mp hxIcc
    have hx1R : (0 : ℝ) ≤ (x : ℝ) := by
      have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
      linarith
    rw [abs_of_nonneg hx1R]
    exact_mod_cast hxX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hbound := hw (X : ℝ) a b d S hX1 ha hb hd hS_curve hS_xs
  rw [hS_card] at hbound
  exact hbound

/-- Second moment of the squareclass-bucket weight against the number of `x ≤ X`. -/
theorem bucketWeight_second_moment_le (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (X : ℕ) (a b : ℤ), 1 ≤ X →
        |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 → |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 →
        (∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
           (M2SizeVarianceModel.bucketWeight a b X d : ℝ) ^ 2) ≤
          C₃ * (X : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hw⟩ := bucketWeight_le_sqrt H₀ hH₀
  refine ⟨C₁, hC₁, ?_⟩
  intro X a b hX ha hb
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hw_le : ∀ d ∈ M2SizeVarianceModel.bucketSupport a b X,
      (M2SizeVarianceModel.bucketWeight a b X d : ℝ) ≤
        C₁ * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    intro d hd
    exact hw X a b d hX ha hb
      (M2SizeVarianceModel.bucketSupport_spec a b X d hd).1
  have hstep : ∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
        (M2SizeVarianceModel.bucketWeight a b X d : ℝ) ^ 2 ≤
      (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) *
        ∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
          (M2SizeVarianceModel.bucketWeight a b X d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hwd : (0 : ℝ) ≤ (M2SizeVarianceModel.bucketWeight a b X d : ℝ) :=
      Nat.cast_nonneg _
    calc (M2SizeVarianceModel.bucketWeight a b X d : ℝ) ^ 2
        = (M2SizeVarianceModel.bucketWeight a b X d : ℝ) *
            (M2SizeVarianceModel.bucketWeight a b X d : ℝ) := sq _
      _ ≤ (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) *
            (M2SizeVarianceModel.bucketWeight a b X d : ℝ) :=
          mul_le_mul_of_nonneg_right (hw_le d hd) hwd
  have hsum_le : (∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
      (M2SizeVarianceModel.bucketWeight a b X d : ℝ)) ≤ (X : ℝ) := by
    exact_mod_cast sum_bucketWeight_le a b X
  calc ∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
        (M2SizeVarianceModel.bucketWeight a b X d : ℝ) ^ 2
      ≤ (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) *
          ∑ d ∈ M2SizeVarianceModel.bucketSupport a b X,
            (M2SizeVarianceModel.bucketWeight a b X d : ℝ) := hstep
    _ ≤ (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) * (X : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C₁ * (X : ℝ) ^ ((3 : ℝ) / 2) := by
        have hpow : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) =
            (X : ℝ) ^ ((3 : ℝ) / 2) := by
          nth_rewrite 2 [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_add hXpos]
          norm_num
        rw [mul_assoc, hpow]
