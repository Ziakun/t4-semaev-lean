-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana's overnight Lean jobs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: local-brain, job ec-cov-m4-core-model-ds

Canonical fixed-model elliptic-curve objects shared by Milestone 4 waves 4C--4E.
-/
module

public import Mathlib
public import EllipticCoverage.Composition.Coverage
public import EllipticCoverage.M1FactorialWords.CleanWords
public import EllipticCoverage.M2SizeVarianceModel.SecondMoment
public import EllipticCoverage.M3HasseChebyshev.HasseWrapper
public import EllipticCoverage.M3Final.SizeChebyshevClose

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace EllipticCoverage.M4Core

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ## Good primes and the fixed short Weierstrass model -/

/-- A prime `p` is good for the integer model `y² = x³ + A x + B` when it is odd and does not
divide the discriminant `4 A³ + 27 B²`. -/
def IsGoodPrime (A B : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2)

/-- The short Weierstrass curve `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrassMod (p : ℕ) (a b : ℤ) : WeierstrassCurve.Affine (ZMod p) :=
  M3HasseChebyshev.shortWeierstrass p (a : ZMod p) (b : ZMod p)

/-- A prime modulus is a nonzero natural, as an instance. -/
instance factPrimeNeZero (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A `Fintype` instance for the affine points, transported from the standard
`WithZero`-of-equation-subtype equivalence.  Mathlib does not provide this instance. -/
noncomputable instance instFintypePoint (p : ℕ) [NeZero p] (a b : ℤ) :
    Fintype (shortWeierstrassMod p a b).Point :=
  letI : Fintype (WithZero {xy : ZMod p × ZMod p //
      (shortWeierstrassMod p a b).Nonsingular xy.1 xy.2}) :=
    show Fintype (Option _) from inferInstance
  Fintype.ofEquiv _ (WeierstrassCurve.Affine.nonsingularPointEquiv (shortWeierstrassMod p a b)).symm

lemma shortWeierstrassMod_Δ (p : ℕ) (a b : ℤ) :
    (shortWeierstrassMod p a b).Δ =
      -16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) :=
  M3HasseChebyshev.shortWeierstrass_Δ p (a : ZMod p) (b : ZMod p)

lemma goodPrime_disc_ne_zero (A B : ℤ) (p : ℕ) (h : IsGoodPrime A B p) :
    (4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2) ≠ 0 := by
  intro hz
  have hpZ : (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) := by
    have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ZMod p) = 0 := by
      push_cast
      simpa using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  exact h.2.2 hpZ

lemma goodPrime_Δ_ne_zero (A B : ℤ) (p : ℕ) (h : IsGoodPrime A B p) :
    (shortWeierstrassMod p A B).Δ ≠ 0 := by
  letI : Fact p.Prime := ⟨h.1⟩
  rw [shortWeierstrassMod_Δ]
  refine mul_ne_zero ?_ (goodPrime_disc_ne_zero A B p h)
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
    have hp2le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp3 : 3 < p := h.2.1
    omega
  have h16 : (-16 : ZMod p) = -((2 : ZMod p) ^ 4) := by ring
  rw [h16]
  exact neg_ne_zero.mpr (pow_ne_zero 4 hp2)

/-! ## Interval point sets -/

/-- Affine nonsingular points whose `x`-coordinate is one of `1, ..., Y` modulo `p`. -/
noncomputable def intervalPoints (p : ℕ) [Fact p.Prime] (a b : ℤ) (Y : ℕ) :
    Finset (shortWeierstrassMod p a b).Point := by
  classical
  exact (Finset.Icc (1 : ℤ) (Y : ℤ)).biUnion fun x =>
    ((Finset.univ.filter fun y : ZMod p =>
        (shortWeierstrassMod p a b).Nonsingular (x : ZMod p) y).attach).image
      fun y => WeierstrassCurve.Affine.Point.some (x : ZMod p) y.1
        (Finset.mem_filter.mp y.2).2

/-- The dilated curve `y² = x³ + A u⁴ x + B u⁶` over `ZMod p`, restricted to `x ∈ {1, ..., Y}`. -/
noncomputable def dilatedIntervalPoints (A B : ℤ) (p : ℕ) [Fact p.Prime] (u Y : ℕ) :
    Finset (shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point :=
  intervalPoints p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) Y

lemma mem_intervalPoints_iff (p : ℕ) [Fact p.Prime] (a b : ℤ) (Y : ℕ)
    {P : (shortWeierstrassMod p a b).Point} :
    P ∈ intervalPoints p a b Y ↔
      ∃ x ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∃ (y : ZMod p) (h : (shortWeierstrassMod p a b).Nonsingular (x : ZMod p) y),
          P = WeierstrassCurve.Affine.Point.some (x : ZMod p) y h := by
  classical
  rw [intervalPoints]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨x, hx, y, rfl⟩
    exact ⟨x, hx, y.1, (Finset.mem_filter.mp y.2).2, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩, by simp⟩

lemma intervalPoints_sym (p : ℕ) [Fact p.Prime] (a b : ℤ) (Y : ℕ)
    {P : (shortWeierstrassMod p a b).Point} (hP : P ∈ intervalPoints p a b Y) :
    -P ∈ intervalPoints p a b Y := by
  classical
  rw [mem_intervalPoints_iff] at hP ⊢
  rcases hP with ⟨x, hx, y, hy, rfl⟩
  refine ⟨x, hx, (shortWeierstrassMod p a b).negY (x : ZMod p) y,
    (WeierstrassCurve.Affine.nonsingular_neg (W' := shortWeierstrassMod p a b)
      (x : ZMod p) y).mpr hy, ?_⟩
  rfl

lemma intervalPoints_mono (p : ℕ) [Fact p.Prime] (a b : ℤ) {Y₁ Y₂ : ℕ} (hY : Y₁ ≤ Y₂) :
    intervalPoints p a b Y₁ ⊆ intervalPoints p a b Y₂ := by
  intro P hP
  rw [mem_intervalPoints_iff] at hP ⊢
  rcases hP with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, Finset.Icc_subset_Icc_right (by exact_mod_cast hY) hx, y, hy, rfl⟩

/-! ### Counting interval points -/

lemma fiber_card_eq_curvePointCount (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (h : IsGoodPrime A B p) (x : ℤ) :
    ((Finset.univ.filter fun y : ZMod p =>
        (shortWeierstrassMod p A B).Nonsingular (x : ZMod p) y).card)
      = M2SizeVarianceModel.curvePointCount p A B x := by
  classical
  haveI : NeZero p := ⟨h.1.ne_zero⟩
  have hΔ : (shortWeierstrassMod p A B).Δ ≠ 0 := goodPrime_Δ_ne_zero A B p h
  have hfilter :
      (Finset.univ.filter fun y : ZMod p =>
        (shortWeierstrassMod p A B).Nonsingular (x : ZMod p) y) =
      (Finset.univ.filter fun y : ZMod p =>
        (shortWeierstrassMod p A B).Equation (x : ZMod p) y) := by
    apply Finset.filter_congr
    intro y _
    exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm
  have hEq : ∀ y : ZMod p,
      (shortWeierstrassMod p A B).Equation (x : ZMod p) y ↔
        y ^ 2 = (M2SizeVarianceModel.curvePoly A B x : ZMod p) := by
    intro y
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [shortWeierstrassMod, M3HasseChebyshev.shortWeierstrass,
      M2SizeVarianceModel.curvePoly]
  rw [hfilter]
  have hset : (Finset.univ.filter fun y : ZMod p =>
        (shortWeierstrassMod p A B).Equation (x : ZMod p) y) =
      (Finset.univ.filter fun y : ZMod p =>
        y ^ 2 = (M2SizeVarianceModel.curvePoly A B x : ZMod p)) := by
    apply Finset.filter_congr
    intro y _
    exact hEq y
  rw [hset]
  rw [M2SizeVarianceModel.curvePointCount]
  congr 1
  ext y
  simp

lemma card_intervalPoints_eq_intervalPointCount (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (h : IsGoodPrime A B p) {Y : ℕ} (hY : Y < p) :
    (intervalPoints p A B Y).card = M2SizeVarianceModel.intervalPointCount p A B Y := by
  classical
  letI : NeZero p := ⟨h.1.ne_zero⟩
  letI : Fact p.Prime := ⟨h.1⟩
  rw [M2SizeVarianceModel.intervalPointCount]
  rw [intervalPoints, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.card_image_of_injective _
      (fun y₁ y₂ hy => Subtype.ext (WeierstrassCurve.Affine.Point.some.inj hy).2)]
    simp [fiber_card_eq_curvePointCount A B p h x]
  · intro x hx x' hx' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [Finset.mem_image, Finset.mem_attach, Finset.mem_filter,
      Finset.mem_univ, true_and, Subtype.exists] at hP hP'
    rcases hP with ⟨y, hy, hPy⟩
    rcases hP' with ⟨y', hy', hPy'⟩
    have hxeq : (x : ZMod p) = (x' : ZMod p) :=
      (WeierstrassCurve.Affine.Point.some.inj (hPy.trans hPy'.symm)).1
    have hxI := Finset.mem_Icc.mp hx
    have hxI' := Finset.mem_Icc.mp hx'
    have hx0 : 0 ≤ x := by omega
    have hx0' : 0 ≤ x' := by omega
    have hxlt : x < (p : ℤ) := by omega
    have hxlt' : x' < (p : ℤ) := by omega
    have hmod := (ZMod.intCast_eq_intCast_iff' x x' p).mp hxeq
    have hxmod : x % (p : ℤ) = x := Int.emod_eq_of_lt hx0 hxlt
    have hxmod' : x' % (p : ℤ) = x' := Int.emod_eq_of_lt hx0' hxlt'
    rw [hxmod, hxmod'] at hmod
    exact hne hmod

/-! ## Two-torsion -/

/-- The `2`-torsion subgroup of the fixed model, as a finite set. -/
noncomputable def twoTorsion (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    Finset (shortWeierstrassMod p a b).Point :=
  Finset.univ.filter fun P => 2 • P = 0

lemma card_twoTorsion_le_four (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (h : IsGoodPrime A B p) :
    (twoTorsion p A B).card ≤ 4 := by
  classical
  let W := shortWeierstrassMod p A B
  letI : NeZero p := ⟨h.1.ne_zero⟩
  letI : Fact p.Prime := ⟨h.1⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
    have hp2le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp3 : 3 < p := h.2.1
    omega
  letI : NeZero (2 : ZMod p) := ⟨hp2⟩
  have h0 : (0 : W.Point) ∈ twoTorsion p A B := by
    simp [twoTorsion]
  have hne : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro hz
    have hcoeff : (W.twoTorsionPolynomial.toPoly).coeff 3 = 0 := by
      rw [hz]; simp
    have ha : W.twoTorsionPolynomial.a = 4 := by
      simp [WeierstrassCurve.twoTorsionPolynomial]
    have h4 : (W.twoTorsionPolynomial.toPoly).coeff 3 = 4 := by
      rw [Cubic.coeff_eq_a, ha]
    rw [h4] at hcoeff
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have h22 : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h22]
      exact mul_ne_zero hp2 hp2
    exact h4ne hcoeff
  have hdeg : W.twoTorsionPolynomial.toPoly.natDegree ≤ 3 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact Cubic.coeff_eq_zero (by omega)
  have hroots : W.twoTorsionPolynomial.toPoly.roots.toFinset.card ≤ 3 := by
    calc
      W.twoTorsionPolynomial.toPoly.roots.toFinset.card
          ≤ Multiset.card W.twoTorsionPolynomial.toPoly.roots :=
            Multiset.toFinset_card_le _
      _ ≤ W.twoTorsionPolynomial.toPoly.natDegree := Polynomial.card_roots' _
      _ ≤ 3 := hdeg
  let f : W.Point → ZMod p
    | 0 => 0
    | WeierstrassCurve.Affine.Point.some x _ _ => x
  have hf_maps : Set.MapsTo f ((twoTorsion p A B).erase 0)
      (W.twoTorsionPolynomial.toPoly.roots.toFinset : Set (ZMod p)) := by
    intro P hP
    simp only [Finset.mem_coe, Finset.mem_erase, twoTorsion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hP
    obtain ⟨hP0, hPtors⟩ := hP
    rcases P with _ | ⟨x, y, hy⟩
    · exact absurd rfl hP0
    · have hsum : WeierstrassCurve.Affine.Point.some x y hy +
          WeierstrassCurve.Affine.Point.some x y hy = 0 := by
        simpa [two_nsmul] using hPtors
      have hroot : W.twoTorsionPolynomial.toPoly.IsRoot x :=
        WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hy hsum
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)
  have hf_inj : Set.InjOn f ((twoTorsion p A B).erase 0 : Set W.Point) := by
    intro P hP Q hQ hfeq
    simp only [Finset.mem_coe, Finset.mem_erase, twoTorsion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hP hQ
    obtain ⟨hP0, hPtors⟩ := hP
    obtain ⟨hQ0, hQtors⟩ := hQ
    rcases P with _ | ⟨x₁, y₁, hy₁⟩
    · exact absurd rfl hP0
    rcases Q with _ | ⟨x₂, y₂, hy₂⟩
    · exact absurd rfl hQ0
    have hx : x₁ = x₂ := hfeq
    have hsumP : WeierstrassCurve.Affine.Point.some x₁ y₁ hy₁ +
        WeierstrassCurve.Affine.Point.some x₁ y₁ hy₁ = 0 := by
      simpa [two_nsmul] using hPtors
    have hsumQ : WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ = 0 := by
      simpa [two_nsmul] using hQtors
    rcases (WeierstrassCurve.Affine.Point.X_eq_iff (W := W)).mp hx with hPQ | hPQ
    · exact hPQ
    · have hQP : WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ =
          -WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ :=
        eq_neg_iff_add_eq_zero.mpr hsumQ
      calc
        WeierstrassCurve.Affine.Point.some x₁ y₁ hy₁ =
            -WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ := hPQ
        _ = WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ := hQP.symm
  have hcard_erase : ((twoTorsion p A B).erase 0).card ≤ 3 := by
    calc
      ((twoTorsion p A B).erase 0).card
          ≤ (W.twoTorsionPolynomial.toPoly.roots.toFinset).card :=
        Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ ≤ 3 := hroots
  have hcard_eq : (twoTorsion p A B).card = ((twoTorsion p A B).erase 0).card + 1 :=
    (Finset.card_erase_add_one h0).symm
  rw [hcard_eq]
  omega

/-! ## Hasse bounds for the fixed model -/

lemma card_point_eq_affPts_add_one (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (h : IsGoodPrime A B p) :
    Fintype.card (shortWeierstrassMod p A B).Point =
      (M3HasseChebyshev.affPts p (A : ZMod p) (B : ZMod p)).card + 1 := by
  letI : NeZero p := ⟨h.1.ne_zero⟩
  letI : Fact p.Prime := ⟨h.1⟩
  let W := M3HasseChebyshev.shortWeierstrass p (A : ZMod p) (B : ZMod p)
  letI : Fintype W.toAffine.Point := instFintypePoint p A B
  have hΔ : W.Δ ≠ 0 := goodPrime_Δ_ne_zero A B p h
  haveI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hpt : Nat.card W.toAffine.Point =
      (M3HasseChebyshev.affPts p (A : ZMod p) (B : ZMod p)).card + 1 := by
    rw [← W.pointCount_eq_card_point, WeierstrassCurve.pointCount_def,
      M3HasseChebyshev.card_shortWeierstrass_eq_affPts]
  have hnat : Nat.card W.toAffine.Point = Fintype.card W.toAffine.Point :=
    Nat.card_eq_fintype_card
  change Fintype.card W.toAffine.Point =
    (M3HasseChebyshev.affPts p (A : ZMod p) (B : ZMod p)).card + 1
  exact hnat.symm.trans hpt

theorem hasse_card_point_bounds (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (_h : IsGoodPrime A B p) (_u : ℕ) (_hu : ¬ (p : ℤ) ∣ (_u : ℤ)) :
    (p : ℝ) + 1 - 2 * Real.sqrt (p : ℝ) ≤
        (Fintype.card (shortWeierstrassMod p A B).Point : ℝ) ∧
      (Fintype.card (shortWeierstrassMod p A B).Point : ℝ) ≤
        (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
  have hprime : IsGoodPrime A B p := _h
  have hΔdisc : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0 :=
    goodPrime_disc_ne_zero A B p hprime
  have hhasse := M3HasseChebyshev.hasse_bound_affPts_of_disc p (by have := hprime.2.1; omega)
    (A : ZMod p) (B : ZMod p) hΔdisc
  have hcard := card_point_eq_affPts_add_one A B p hprime
  rw [hcard]
  push_cast
  have hbounds := abs_le.mp hhasse
  constructor <;> nlinarith [Real.sqrt_nonneg (p : ℝ)]

/-! ## Additive energy and normalisations -/

/-- The `m`-fold additive energy of a finite set, defined via representation counts. -/
noncomputable def additiveEnergy {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : ℕ :=
  ∑ y ∈ Composition.mF F m, (Composition.fiberCard F m y) ^ 2

/-- The additive energy normalised by `|F| ^ (2m)`. -/
noncomputable def normalizedEnergy {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : ℝ :=
  (additiveEnergy F m : ℝ) / ((F.card : ℝ) ^ (2 * m))

/-- The ordered-word sumset `Composition.mF` coincides with the multiset sumset
`M1FactorialWords.mSumset`. -/
theorem mF_eq_mSumset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (F : Finset G) (m : ℕ) :
    Composition.mF F m = M1FactorialWords.mSumset F m := by
  apply Finset.Subset.antisymm
  · intro y hy
    have hy' : y ∈ Composition.multisetSums F m :=
      Composition.mF_subset_multisetSums F m hy
    rw [Composition.multisetSums, Finset.mem_image] at hy'
    obtain ⟨f, hf, hsum⟩ := hy'
    obtain ⟨hfm, hsup⟩ := Finset.mem_finsuppAntidiag.1 hf
    have hcard : (Finsupp.toMultiset f).card = m := by
      rw [Finsupp.card_toMultiset]
      have h2 : f.sum (fun _ => id) = ∑ a ∈ f.support, f a := by
        rw [Finsupp.sum]; rfl
      rw [h2, ← hfm]
      exact Finset.sum_subset hsup
        (fun a _ haf => Finsupp.notMem_support_iff.1 haf)
    rw [M1FactorialWords.mem_mSumset]
    refine ⟨Sym.mk (Finsupp.toMultiset f) hcard, ?_, ?_⟩
    · rw [Finset.mem_sym_iff]
      intro a ha
      change a ∈ Finsupp.toMultiset f at ha
      exact hsup ((Finsupp.mem_toMultiset f a).1 ha)
    · simpa using hsum
  · intro y hy
    rw [M1FactorialWords.mem_mSumset] at hy
    obtain ⟨s, hs, hsum⟩ := hy
    refine Composition.multisetSums_subset_mF F m ?_
    rw [Composition.multisetSums, Finset.mem_image]
    refine ⟨Multiset.toFinsupp (s : Multiset G), ?_, ?_⟩
    · rw [Finset.mem_finsuppAntidiag]
      constructor
      · have hsub : (s : Multiset G).toFinset ⊆ F := by
          intro a ha
          exact Finset.mem_sym_iff.1 hs a (Multiset.mem_toFinset.1 ha)
        rw [← Finset.sum_subset hsub (fun a _ haf => by
          rw [Multiset.toFinsupp_apply]
          exact Multiset.count_eq_zero.2 (fun hc => haf (Multiset.mem_toFinset.2 hc)))]
        calc ∑ a ∈ (s : Multiset G).toFinset,
              (Multiset.toFinsupp (s : Multiset G)) a
            = ∑ a ∈ (s : Multiset G).toFinset, (s : Multiset G).count a := by
                simp [Multiset.toFinsupp_apply]
          _ = (s : Multiset G).card := Multiset.toFinset_sum_count_eq _
          _ = m := Sym.card_coe
      · rw [Multiset.toFinsupp_support]
        intro a ha
        exact Finset.mem_sym_iff.1 hs a (Multiset.mem_toFinset.1 ha)
    · rw [Multiset.toFinsupp_toMultiset]
      exact hsum

/-- The fraction of unordered `r`-multisets from `F` whose sum is unique among such multisets. -/
noncomputable def uniqueWordFraction {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (r : ℕ) : ℝ :=
  (((F.sym r).filter fun s : Sym G r =>
      ((F.sym r).filter fun t : Sym G r => (t : Multiset G).sum = (s : Multiset G).sum).card = 1).card : ℝ) /
    ((F.sym r).card : ℝ)

/-- The fraction of targets in `mF F r` with exactly one ordered representation. -/
noncomputable def uniqueTargetFraction {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (r : ℕ) : ℝ :=
  (((Composition.mF F r).filter fun y => Composition.fiberCard F r y = 1).card : ℝ) /
    ((Composition.mF F r).card : ℝ)

end EllipticCoverage.M4Core
