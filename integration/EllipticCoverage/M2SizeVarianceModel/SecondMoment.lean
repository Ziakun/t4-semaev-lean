-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.ZMod.Basic
public import EllipticCoverage.M2PVClose.SizeVariance
public import EllipticCoverage.M2SizeVarianceModel.ReciprocityClasses

@[expose] public section

/-!
# Second moment and elliptic-curve bucket characters

This file contains the analytic second-moment input used by the size-variance
model.  It expands the squared modulus of a weighted Jacobi sum, applies the
diagonal and off-diagonal estimates from `M2PVClose.SizeVariance`, and records
the exact character-sum identity for point counts on a short Weierstrass curve.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace EllipticCoverage.M2SizeVarianceModel

/-! ## Squarefree core and square root of an integer -/

noncomputable def natSqRoot (n : ℕ) : ℕ := Classical.choose (exists_sq_mul_squarefree n)

noncomputable def natSqCore (n : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree n))

lemma natSqRoot_sq_mul_natSqCore (n : ℕ) :
    natSqRoot n ^ 2 * natSqCore n = n ∧ Squarefree (natSqCore n) := by
  unfold natSqRoot natSqCore
  exact Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree n))

noncomputable def squarefreeCore (z : ℤ) : ℤ :=
  if z < 0 then -((natSqCore z.natAbs : ℕ) : ℤ) else ((natSqCore z.natAbs : ℕ) : ℤ)

noncomputable def squareRoot (z : ℤ) : ℤ := ((natSqRoot z.natAbs : ℕ) : ℤ)

lemma squarefreeCore_natAbs (z : ℤ) : (squarefreeCore z).natAbs = natSqCore z.natAbs := by
  unfold squarefreeCore
  by_cases h : z < 0 <;> simp [h]

lemma squareRoot_sq_mul_squarefreeCore (z : ℤ) :
    squareRoot z ^ 2 * squarefreeCore z = z ∧ Squarefree (squarefreeCore z) := by
  have hspec := natSqRoot_sq_mul_natSqCore z.natAbs
  have hsq_nat : Squarefree (natSqCore z.natAbs) := hspec.2
  have hsq : Squarefree (squarefreeCore z) := by
    rw [← Int.squarefree_natAbs, squarefreeCore_natAbs]; exact hsq_nat
  constructor
  · unfold squarefreeCore squareRoot
    by_cases h : z < 0
    · rw [ite_eq_left h]
      have hz : (z.natAbs : ℤ) = -z := by
        have := Int.natAbs_of_nonneg (a := -z) (by omega); rwa [Int.natAbs_neg] at this
      calc (↑(natSqRoot z.natAbs) : ℤ) ^ 2 * -↑(natSqCore z.natAbs)
          = - (((↑(natSqRoot z.natAbs) : ℤ) ^ 2) * ↑(natSqCore z.natAbs)) := by ring
        _ = - ((natSqRoot z.natAbs ^ 2 * natSqCore z.natAbs : ℕ) : ℤ) := by push_cast; ring
        _ = - (z.natAbs : ℤ) := by rw [hspec.1]
        _ = z := by rw [hz]; ring
    · rw [ite_eq_right h]
      have hz : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (le_of_not_gt h)
      calc (↑(natSqRoot z.natAbs) : ℤ) ^ 2 * ↑(natSqCore z.natAbs)
          = ((natSqRoot z.natAbs ^ 2 * natSqCore z.natAbs : ℕ) : ℤ) := by push_cast; ring
        _ = (z.natAbs : ℤ) := by rw [hspec.1]
        _ = z := hz
  · exact hsq

/-! ## Curve point counts -/

def curvePoly (a b x : ℤ) : ℤ := x^3 + a*x + b

lemma legendreSym_curvePoly_eq_core_sub (p : ℕ) [Fact p.Prime]
    (a b x : ℤ) :
    legendreSym p (curvePoly a b x) =
      legendreSym p (squarefreeCore (curvePoly a b x)) -
        (if (p:ℤ) ∣ squareRoot (curvePoly a b x) then
          legendreSym p (squarefreeCore (curvePoly a b x)) else 0) := by
  let z := curvePoly a b x
  let e := squareRoot z
  let d := squarefreeCore z
  have hspec := squareRoot_sq_mul_squarefreeCore z
  change legendreSym p z = legendreSym p d - (if (p:ℤ) ∣ e then legendreSym p d else 0)
  by_cases h : (p:ℤ) ∣ e
  · have hzdvd : (p:ℤ) ∣ z := by
      rw [← hspec.1, pow_two]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h e) d
    have hz0 : (z : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hzdvd
    have hz : legendreSym p z = 0 := (legendreSym.eq_zero_iff p z).mpr hz0
    rw [hz, ite_eq_left h]; ring
  · have hne : (e : ZMod p) ≠ 0 := by
      intro h0; exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp h0)
    have hsq : legendreSym p (e^2) = 1 := by
      rw [pow_two, legendreSym.mul p e e, ← pow_two]; exact legendreSym.sq_one p hne
    have hzeq : legendreSym p z = legendreSym p d := by
      calc legendreSym p z = legendreSym p (e^2 * d) := by rw [← hspec.1]
        _ = legendreSym p (e^2) * legendreSym p d := legendreSym.mul p _ _
        _ = 1 * legendreSym p d := by rw [hsq]
        _ = legendreSym p d := one_mul _
    rw [hzeq, ite_eq_right h]; ring

noncomputable def curvePointCount (p : ℕ) [NeZero p] (a b : ℤ) (x : ℤ) : ℕ :=
  {y : ZMod p | y^2 = (curvePoly a b x : ZMod p)}.toFinset.card

noncomputable def intervalPointCount (p : ℕ) [NeZero p] (a b : ℤ) (X : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ), curvePointCount p a b x

noncomputable def bucketWeight (a b : ℤ) (X : ℕ) (d : ℤ) : ℕ :=
  ((Finset.Icc (1:ℤ) (X:ℤ)).filter (fun x => squarefreeCore (curvePoly a b x) = d)).card

lemma curvePointCount_eq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2)
    (a b : ℤ) (x : ℤ) :
    (curvePointCount p a b x : ℤ) = 1 + legendreSym p (curvePoly a b x) := by
  have h := legendreSym.card_sqrts (p:=p) hp2 (curvePoly a b x)
  unfold curvePointCount; rw [h]; ring

lemma sum_Icc_one_int (X : ℕ) :
    (∑ _x ∈ Finset.Icc (1:ℤ) (X:ℤ), (1:ℤ)) = (X:ℤ) := by
  rw [Finset.sum_const, Int.card_Icc]; simp

theorem elliptic_interval_card_eq_jacobi_sum
    (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (a b : ℤ) (X : ℕ) :
    (intervalPointCount p a b X : ℤ)
      = (X : ℤ) + ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ), legendreSym p (curvePoly a b x) := by
  unfold intervalPointCount
  rw [Nat.cast_sum]
  calc ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ), (curvePointCount p a b x : ℤ)
      = ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ), (1 + legendreSym p (curvePoly a b x)) := by
        apply Finset.sum_congr rfl; intro x _; rw [curvePointCount_eq p hp2]
    _ = (∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ), (1:ℤ)) +
          ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ), legendreSym p (curvePoly a b x) := by
        rw [Finset.sum_add_distrib]
    _ = (X : ℤ) + ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ), legendreSym p (curvePoly a b x) := by
        rw [sum_Icc_one_int]

theorem elliptic_interval_card_eq_bucket_sum
    (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (a b : ℤ) (X : ℕ) :
    (intervalPointCount p a b X : ℤ)
      = (X : ℤ) +
          ∑ d ∈ (Finset.Icc (1:ℤ) (X:ℤ)).image (fun x => squarefreeCore (curvePoly a b x)),
            (bucketWeight a b X d : ℤ) * legendreSym p d
        - ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ),
            (if (p:ℤ) ∣ squareRoot (curvePoly a b x) then
              legendreSym p (squarefreeCore (curvePoly a b x)) else 0) := by
  rw [elliptic_interval_card_eq_jacobi_sum p hp2]
  let s := Finset.Icc (1:ℤ) (X:ℤ)
  let g := fun x : ℤ => squarefreeCore (curvePoly a b x)
  let t := s.image g
  have hpoint : ∀ x ∈ s, legendreSym p (curvePoly a b x)
      = legendreSym p (g x) -
        (if (p:ℤ) ∣ squareRoot (curvePoly a b x) then legendreSym p (g x) else 0) := by
    intro x _; exact legendreSym_curvePoly_eq_core_sub p a b x
  have hmaps : ∀ x ∈ s, g x ∈ t := fun x hx => Finset.mem_image_of_mem g hx
  have hgroup : (∑ x ∈ s, legendreSym p (g x))
      = ∑ d ∈ t, (bucketWeight a b X d : ℤ) * legendreSym p d := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => legendreSym p (g x))]
    apply Finset.sum_congr rfl
    intro d _
    have hconst : (∑ x ∈ s.filter (fun x => g x = d), legendreSym p (g x))
        = ∑ x ∈ s.filter (fun x => g x = d), legendreSym p d := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rfl
  calc (X : ℤ) + ∑ x ∈ s, legendreSym p (curvePoly a b x)
      = (X : ℤ) + ∑ x ∈ s, (legendreSym p (g x) -
          (if (p:ℤ) ∣ squareRoot (curvePoly a b x) then legendreSym p (g x) else 0)) := by
        rw [Finset.sum_congr rfl hpoint]
    _ = (X : ℤ) + ((∑ x ∈ s, legendreSym p (g x)) -
          ∑ x ∈ s, (if (p:ℤ) ∣ squareRoot (curvePoly a b x) then legendreSym p (g x) else 0)) := by
        rw [Finset.sum_sub_distrib]
    _ = (X : ℤ) + ((∑ d ∈ t, (bucketWeight a b X d : ℤ) * legendreSym p d) -
          ∑ x ∈ s, (if (p:ℤ) ∣ squareRoot (curvePoly a b x) then legendreSym p (g x) else 0)) := by
        rw [hgroup]
    _ = (X : ℤ) +
          ∑ d ∈ (Finset.Icc (1:ℤ) (X:ℤ)).image (fun x => squarefreeCore (curvePoly a b x)),
            (bucketWeight a b X d : ℤ) * legendreSym p d
        - ∑ x ∈ Finset.Icc (1:ℤ) (X:ℤ),
            (if (p:ℤ) ∣ squareRoot (curvePoly a b x) then
              legendreSym p (squarefreeCore (curvePoly a b x)) else 0) := by
        ring

/-! ## Expansion of the second moment -/

lemma second_moment_expansion_gen (D : Finset ℤ) (w : ℤ → ℂ) (g : ℤ → ℕ) (H : ℕ) :
    (∑ t ∈ Finset.Icc 1 H,
        ‖∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ)‖ ^ 2)
      = ∑ d ∈ D, ∑ d' ∈ D,
          (w d * (starRingEnd ℂ) (w d') *
            (∑ t ∈ Finset.Icc 1 H,
              (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ))).re := by
  have hconj : ∀ t : ℕ, (starRingEnd ℂ) (∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ))
      = ∑ d ∈ D, (starRingEnd ℂ) (w d) * (jacobiSym (t:ℤ) (g d) : ℂ) := by
    intro t
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [map_mul, map_intCast]
  have hcast : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hstep : ∀ t ∈ Finset.Icc 1 H,
      ‖∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ)‖ ^ 2
        = (∑ d ∈ D, ∑ d' ∈ D,
            w d * (starRingEnd ℂ) (w d') *
              ((jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ))).re := by
    intro t _
    have h1 : ‖∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ)‖ ^ 2
        = ((∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ)) *
            (starRingEnd ℂ) (∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ))).re := by
      rw [← hcast, Complex.ofReal_re]
    rw [h1, hconj t, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro d' _
    ring
  rw [Finset.sum_congr rfl hstep]
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d' _
  rw [Finset.mul_sum]
  simp_rw [Complex.re_sum]

lemma offDiagonal_spec {e f : ℕ} (he0 : e ≠ 0) (_hf0 : f ≠ 0)
    (hoe : Odd e) (hof : Odd f) (hse : Squarefree e) (hsf : Squarefree f)
    (hne : e ≠ f) :
    let s := e * f / (Nat.gcd e f)^2
    2 ≤ s ∧ Odd s ∧ Squarefree s := by
  intro s
  have hgpos : 0 < Nat.gcd e f := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left e f)
    (Nat.pos_of_ne_zero he0)
  set g := Nat.gcd e f with hg
  have hge : g ∣ e := by rw [hg]; exact Nat.gcd_dvd_left e f
  have hgf : g ∣ f := by rw [hg]; exact Nat.gcd_dvd_right e f
  have hdiv : e * f / (Nat.gcd e f)^2 = (e / g) * (f / g) := by
    rw [← hg, pow_two, Nat.mul_div_mul_comm hge hgf]
  have hcop : Nat.Coprime (e / g) (f / g) := by
    rw [hg]; exact Nat.coprime_div_gcd_div_gcd hgpos
  have hoe' : Odd (e / g) := Nat.Odd.of_mul_left (by
    have h := hoe; rw [← Nat.div_mul_cancel hge] at h; exact h)
  have hof' : Odd (f / g) := Nat.Odd.of_mul_left (by
    have h := hof; rw [← Nat.div_mul_cancel hgf] at h; exact h)
  have hse' : Squarefree (e / g) := hse.squarefree_of_dvd (Nat.div_dvd_of_dvd hge)
  have hsf' : Squarefree (f / g) := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hgf)
  have hodd : Odd ((e / g) * (f / g)) := Nat.odd_mul.mpr ⟨hoe', hof'⟩
  have hsq : Squarefree ((e / g) * (f / g)) :=
    (Nat.squarefree_mul hcop).mpr ⟨hse', hsf'⟩
  have hne1 : (e / g) * (f / g) ≠ 1 := by
    intro h
    have h1 : e / g = 1 := Nat.eq_one_of_mul_eq_one_right h
    have h2 : f / g = 1 := Nat.eq_one_of_mul_eq_one_left h
    apply hne
    rw [← Nat.div_mul_cancel hge, ← Nat.div_mul_cancel hgf, h1, h2]
  rw [show s = (e / g) * (f / g) from hdiv] at *
  obtain ⟨k, hk⟩ := hodd
  refine ⟨by omega, ⟨k, hk⟩, hsq⟩

lemma integer_moment_le (D : Finset ℤ) (w : ℤ → ℂ) (g : ℤ → ℕ) (H : ℕ)
    (hg0 : ∀ d ∈ D, g d ≠ 0)
    (hodd : ∀ d ∈ D, Odd (g d))
    (hsq : ∀ d ∈ D, Squarefree (g d))
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, g d = g d' → d = d') :
    (∑ t ∈ Finset.Icc 1 H,
        ‖∑ d ∈ D, w d * (jacobiSym (t:ℤ) (g d) : ℂ)‖ ^ 2)
      ≤ ∑ d ∈ D, ∑ d' ∈ D,
            if d = d' then ‖w d‖ ^ 2 * (H : ℝ)
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
              (2 * Real.sqrt (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) *
                (1 + Real.log (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ))) := by
  rw [second_moment_expansion_gen]
  apply Finset.sum_le_sum
  intro d hd
  apply Finset.sum_le_sum
  intro d' hd'
  calc (w d * (starRingEnd ℂ) (w d') *
          (∑ t ∈ Finset.Icc 1 H,
            (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ))).re
      ≤ ‖w d * (starRingEnd ℂ) (w d') *
          (∑ t ∈ Finset.Icc 1 H,
            (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ))‖ :=
        Complex.re_le_norm _
    _ = ‖w d‖ * ‖w d'‖ *
          ‖∑ t ∈ Finset.Icc 1 H,
            (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ)‖ := by
        rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj]
    _ ≤ if d = d' then ‖w d‖ ^ 2 * (H : ℝ)
        else ‖w d‖ * ‖w d'‖ *
          ((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
          (2 * Real.sqrt (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) *
            (1 + Real.log (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ))) := by
        by_cases h : d = d'
        · subst h
          rw [ite_eq_left rfl]
          have hdiag := EllipticCoverage.M2PVClose.diagonal_bound (e := g d) (H := H) (hg0 d hd)
          have hC : (∑ t ∈ Finset.Icc 1 H,
              (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d) : ℂ))
              = ∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) (g d) : ℂ)^2 := by
            apply Finset.sum_congr rfl; intro t _; rw [pow_two]
          rw [hC]
          calc ‖w d‖ * ‖w d‖ *
                ‖∑ t ∈ Finset.Icc 1 H, (jacobiSym (t:ℤ) (g d) : ℂ)^2‖
              ≤ ‖w d‖ * ‖w d‖ * (H : ℝ) := by
                apply mul_le_mul_of_nonneg_left hdiag
                positivity
            _ = ‖w d‖ ^ 2 * (H : ℝ) := by ring
        · rw [ite_eq_right h]
          have hgf : g d ≠ g d' := by
            intro heq; exact h (hinj d hd d' hd' heq)
          have hspec := offDiagonal_spec (e := g d) (f := g d')
            (hg0 d hd) (hg0 d' hd') (hodd d hd) (hodd d' hd')
            (hsq d hd) (hsq d' hd') hgf
          have hcorr := EllipticCoverage.M2PVClose.correlation_norm_le (e := g d) (f := g d')
            (H := H) (hg0 d hd) (hg0 d' hd') hspec.1 hspec.2.1 hspec.2.2
          calc ‖w d‖ * ‖w d'‖ *
                ‖∑ t ∈ Finset.Icc 1 H,
                  (jacobiSym (t:ℤ) (g d) : ℂ) * (jacobiSym (t:ℤ) (g d') : ℂ)‖
              ≤ ‖w d‖ * ‖w d'‖ *
                (((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
                  (2 * Real.sqrt (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) *
                    (1 + Real.log (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ)))) := by
                apply mul_le_mul_of_nonneg_left hcorr
                positivity
            _ = ‖w d‖ * ‖w d'‖ *
                ((Nat.gcd (g d) (g d')).divisors.card : ℝ) *
                (2 * Real.sqrt (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ) *
                  (1 + Real.log (((g d * g d') / (Nat.gcd (g d) (g d'))^2 : ℕ) : ℝ))) := by
                ring

/-! ## Sign-class decomposition for the prime second moment -/

def kappaIndex (κ : ℤ) : Fin 4 :=
  if κ = 1 then 0 else if κ = -1 then 1 else if κ = 2 then 2 else 3

def classKappa (i : Fin 4) : ℤ :=
  if i = 0 then 1 else if i = 1 then -1 else if i = 2 then 2 else -2

def e4Index (e : ℕ) : Fin 2 := if e % 4 = 1 then 0 else 1

def classE4 (j : Fin 2) : ℕ := if j = 0 then 1 else 3

def classIdx (d : ℤ) : Fin 4 × Fin 2 :=
  (kappaIndex (kappaOf d), e4Index (oddPartOf d))

def Dclass (D : Finset ℤ) (c : Fin 4 × Fin 2) : Finset ℤ :=
  D.filter (fun d => classIdx d = c)

lemma classKappa_mem (i : Fin 4) :
    classKappa i = 1 ∨ classKappa i = -1 ∨ classKappa i = 2 ∨ classKappa i = -2 := by
  fin_cases i <;> simp [classKappa]

lemma classE4_mem (j : Fin 2) : classE4 j = 1 ∨ classE4 j = 3 := by
  fin_cases j <;> simp [classE4]

lemma classKappa_kappaIndex {κ : ℤ}
    (hκ : κ = 1 ∨ κ = -1 ∨ κ = 2 ∨ κ = -2) :
    classKappa (kappaIndex κ) = κ := by
  rcases hκ with rfl | rfl | rfl | rfl <;> simp [kappaIndex, classKappa]

lemma classE4_e4Index {e : ℕ} (he : Odd e) : classE4 (e4Index e) = e % 4 := by
  have h4 : e % 4 = 1 ∨ e % 4 = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp he)
  rcases h4 with h | h <;> simp [e4Index, classE4, h]

lemma classIdx_fst (d : ℤ) : (classIdx d).1 = kappaIndex (kappaOf d) := rfl

lemma classIdx_snd (d : ℤ) : (classIdx d).2 = e4Index (oddPartOf d) := rfl

lemma classIdx_eq_kappa {d d' : ℤ} (h : classIdx d = classIdx d') :
    kappaOf d = kappaOf d' := by
  have hfst : kappaIndex (kappaOf d) = kappaIndex (kappaOf d') := by
    simpa only [classIdx_fst] using congrArg Prod.fst h
  have := congrArg classKappa hfst
  rwa [classKappa_kappaIndex (kappaOf_mem d),
    classKappa_kappaIndex (kappaOf_mem d')] at this

lemma oddPartOf_ne_zero {d : ℤ} (hd : d ≠ 0) : oddPartOf d ≠ 0 := by
  intro h
  have hdec := eq_kappa_mul_oddPart d
  rw [h] at hdec
  exact hd (by simpa using hdec)

lemma class_moment_le (D : Finset ℤ) (w : ℤ → ℂ) (H : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, oddPartOf d = oddPartOf d' → d = d') :
    (∑ t ∈ Finset.Icc 1 H,
        ‖∑ d ∈ D, w d * (jacobiSym (t:ℤ) (oddPartOf d) : ℂ)‖ ^ 2)
      ≤ ∑ d ∈ D, ∑ d' ∈ D,
          if d = d' then ‖w d‖ ^ 2 * (H : ℝ)
          else ‖w d‖ * ‖w d'‖ *
            ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
            (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
              (1 + Real.log (((oddPartOf d * oddPartOf d') /
                (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ))) := by
  exact integer_moment_le D w (fun d => oddPartOf d) H
    (fun d hd => oddPartOf_ne_zero (hD d hd).1)
    (fun d hd => oddPartOf_odd (hD d hd).2)
    (fun d hd => oddPartOf_squarefree (hD d hd).2)
    hinj

lemma odd_mod_eight (p : ℕ) (hp : Odd p) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
  interval_cases h : p % 8 <;> omega

lemma class_norm_sum_sq_le (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (D : Finset ℤ) (w : ℤ → ℂ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs) :
    ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2
      ≤ (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
          ‖∑ d ∈ Dclass D c, w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)‖ ^ 2 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := odd_mod_eight p hpodd
  let X : (Fin 4 × Fin 2) → ℂ := fun c =>
    ∑ d ∈ Dclass D c, w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)
  let ε : (Fin 4 × Fin 2) → ℤ := fun c =>
    epsValue (classKappa c.1) (classE4 c.2) (p % 8)
  have hterm : ∀ d ∈ D, w d * (jacobiSym d p : ℂ)
      = (epsValue (kappaOf d) (oddPartOf d % 4) (p % 8) : ℂ) *
          (w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)) := by
    intro d hd
    have hodd := oddPartOf_odd (hD d hd).2
    have hdec := eq_kappa_mul_oddPart d
    have hrec := jacobi_reciprocity_class p (oddPartOf d) hp hp2 hodd
      (kappaOf d) (kappaOf_mem d)
    have hrec' : (jacobiSym d p : ℤ)
        = epsValue (kappaOf d) (oddPartOf d % 4) (p % 8) *
            jacobiSym (p:ℤ) (oddPartOf d) := by
      conv_lhs => rw [hdec]
      exact hrec
    rw [hrec']
    push_cast
    ring
  have hsign : ∀ (c : Fin 4 × Fin 2) (d : ℤ), d ∈ Dclass D c →
      epsValue (kappaOf d) (oddPartOf d % 4) (p % 8)
        = epsValue (classKappa c.1) (classE4 c.2) (p % 8) := by
    intro c d hd
    have hcd : classIdx d = c := (Finset.mem_filter.mp hd).2
    have hk : kappaOf d = classKappa c.1 := by
      have h1 : c.1 = kappaIndex (kappaOf d) := by
        rw [← hcd]; rfl
      rw [h1]
      exact (classKappa_kappaIndex (kappaOf_mem d)).symm
    have he : oddPartOf d % 4 = classE4 c.2 := by
      have h1 : c.2 = e4Index (oddPartOf d) := by
        rw [← hcd]; rfl
      rw [h1]
      exact (classE4_e4Index (oddPartOf_odd (hD d (Finset.mem_filter.mp hd).1).2)).symm
    rw [hk, he]
  have hpart : (∑ d ∈ D,
        (epsValue (kappaOf d) (oddPartOf d % 4) (p % 8) : ℂ) *
          (w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)))
      = ∑ c, (ε c : ℂ) * X c := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := D) (t := Finset.univ)
      (g := classIdx)
      (f := fun d => (epsValue (kappaOf d) (oddPartOf d % 4) (p % 8) : ℂ) *
        (w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)))
      (fun d _ => Finset.mem_univ (classIdx d))]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hsign c d hd]
  calc ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2
      = ‖∑ d ∈ D, (epsValue (kappaOf d) (oddPartOf d % 4) (p % 8) : ℂ) *
          (w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ))‖ ^ 2 := by
        rw [Finset.sum_congr rfl hterm]
    _ = ‖∑ c, (ε c : ℂ) * X c‖ ^ 2 := by rw [hpart]
    _ ≤ (Fintype.card (Fin 4 × Fin 2) : ℝ) * ∑ c, ‖X c‖ ^ 2 := by
        apply norm_eps_sum_sq_le
        intro c
        exact epsValue_eq_one_or_neg_one (classKappa c.1) (classE4 c.2) (p % 8)
          (classKappa_mem c.1) (classE4_mem c.2) h8
    _ = (8 : ℝ) * ∑ c, ‖X c‖ ^ 2 := by
        norm_num [Fintype.card_prod]


lemma sum_class_pairs_eq {α β : Type*} [Fintype β] [DecidableEq β]
    (D : Finset α) (κ : α → β) (B : α → α → ℝ) :
    (∑ c : β, ∑ d ∈ D.filter (fun d => κ d = c),
        ∑ d' ∈ D.filter (fun d' => κ d' = c), B d d')
      = ∑ d ∈ D, ∑ d' ∈ D, if κ d = κ d' then B d d' else 0 := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro d' _hd'
  by_cases h : κ d = κ d' <;> simp [h, eq_comm]

set_option maxHeartbeats 8000000 in
theorem prime_jacobi_second_moment_class_le
    (D : Finset ℤ) (w : ℤ → ℂ) (P : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
          ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
            if d = d' then ‖w d‖ ^ 2 * ((2 * P : ℕ) : ℝ)
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
              (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
                (1 + Real.log (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ))) := by
  let S := (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2)
  have hper : ∀ p ∈ S,
      ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2
        ≤ (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
            ‖∑ d ∈ Dclass D c, w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)‖ ^ 2 := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp).2.2
    exact class_norm_sum_sq_le p hpp hp2 D w hD
  calc (∑ p ∈ S, ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ ∑ p ∈ S, (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
          ‖∑ d ∈ Dclass D c, w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum hper
    _ = (8 : ℝ) * ∑ p ∈ S, ∑ c : Fin 4 × Fin 2,
          ‖∑ d ∈ Dclass D c, w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (8 : ℝ) * ∑ c : Fin 4 × Fin 2, ∑ p ∈ S,
          ‖∑ d ∈ Dclass D c, w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)‖ ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ (8 : ℝ) * ∑ c : Fin 4 × Fin 2,
          ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
            if d = d' then ‖w d‖ ^ 2 * ((2 * P : ℕ) : ℝ)
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
              (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
                (1 + Real.log (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro c _
        have hsub : S ⊆ Finset.Icc 1 (2 * P) := by
          intro p hp
          have hpI : P ≤ p ∧ p < 2 * P := by
            simpa [S, Finset.mem_Ico] using (Finset.mem_filter.mp hp).1
          have hpge : 2 ≤ p := (Finset.mem_filter.mp hp).2.1.two_le
          rw [Finset.mem_Icc]
          constructor <;> omega
        have hDc : ∀ d ∈ Dclass D c, d ≠ 0 ∧ Squarefree d.natAbs := by
          intro d hd
          have hd' : d ∈ D ∧ classIdx d = c := by simpa [Dclass] using hd
          exact hD d hd'.1
        have hinj : ∀ d ∈ Dclass D c, ∀ d' ∈ Dclass D c,
            oddPartOf d = oddPartOf d' → d = d' := by
          intro d hd d' hd' he
          have hdmem : d ∈ D ∧ classIdx d = c := by simpa [Dclass] using hd
          have hdmem' : d' ∈ D ∧ classIdx d' = c := by simpa [Dclass] using hd'
          have hcd : classIdx d = c := hdmem.2
          have hcd' : classIdx d' = c := hdmem'.2
          have hk : kappaOf d = kappaOf d' := classIdx_eq_kappa (hcd.trans hcd'.symm)
          calc d = kappaOf d * (oddPartOf d : ℤ) := eq_kappa_mul_oddPart d
            _ = kappaOf d' * (oddPartOf d' : ℤ) := by rw [hk, he]
            _ = d' := (eq_kappa_mul_oddPart d').symm
        calc (∑ p ∈ S,
              ‖∑ d ∈ Dclass D c, w d * (jacobiSym (p:ℤ) (oddPartOf d) : ℂ)‖ ^ 2)
            ≤ ∑ t ∈ Finset.Icc 1 (2 * P),
                ‖∑ d ∈ Dclass D c, w d * (jacobiSym (t:ℤ) (oddPartOf d) : ℂ)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (by
                intro t ht hnot
                positivity)
          _ ≤ ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
                if d = d' then ‖w d‖ ^ 2 * ((2 * P : ℕ) : ℝ)
                else ‖w d‖ * ‖w d'‖ *
                  ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
                  (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                      (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
                    (1 + Real.log (((oddPartOf d * oddPartOf d') /
                      (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ))) :=
              class_moment_le (Dclass D c) w (2 * P) hDc hinj

set_option maxHeartbeats 8000000 in
theorem prime_jacobi_second_moment_le
    (D : Finset ℤ) (w : ℤ → ℂ) (P : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * ((((2 * P : ℕ) : ℝ) * ∑ d ∈ D, ‖w d‖ ^ 2)
        + ∑ d ∈ D, ∑ d' ∈ D,
            if d = d' then 0
            else ‖w d‖ * ‖w d'‖ *
              ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
              (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
                (1 + Real.log (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ)))) := by
  let H : ℝ := ((2 * P : ℕ) : ℝ)
  let A : ℤ → ℝ := fun d => ‖w d‖ ^ 2 * H
  let B : ℤ → ℤ → ℝ := fun d d' =>
    ‖w d‖ * ‖w d'‖ *
      ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
      (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
          (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
        (1 + Real.log (((oddPartOf d * oddPartOf d') /
          (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ)))
  let classTotal : ℝ := ∑ c : Fin 4 × Fin 2,
    ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
      if d = d' then A d else B d d'
  let diag : ℝ := H * ∑ d ∈ D, ‖w d‖ ^ 2
  let off : ℝ := ∑ d ∈ D, ∑ d' ∈ D, if d = d' then 0 else B d d'
  have hclass : (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2) ≤ (8 : ℝ) * classTotal := by
    simpa [classTotal, A, B, H, Dclass]
      using prime_jacobi_second_moment_class_le D w P hD
  have hsplit : classTotal =
      (∑ c : Fin 4 × Fin 2, ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
        if d = d' then A d else 0)
      + ∑ c : Fin 4 × Fin 2, ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
        if d = d' then 0 else B d d' := by
    dsimp [classTotal]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d' _
    by_cases h : d = d' <;> simp [h]
  have hdiag : (∑ c : Fin 4 × Fin 2, ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
        if d = d' then A d else 0) = diag := by
    have h1 : ∀ c : Fin 4 × Fin 2,
        (∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c, if d = d' then A d else 0)
          = ∑ d ∈ Dclass D c, A d := by
      intro c
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_ite_eq]
      simp [hd]
    simp_rw [h1]
    have h2 : (∑ c : Fin 4 × Fin 2, ∑ d ∈ Dclass D c, A d) = ∑ d ∈ D, A d := by
      simpa [Dclass] using (Finset.sum_fiberwise_of_maps_to
        (s := D) (t := Finset.univ) (g := classIdx) (f := A)
        (fun d _ => Finset.mem_univ (classIdx d)))
    rw [h2]
    dsimp [diag, A]
    rw [← Finset.sum_mul]
    ring
  have hclass_off :
      (∑ c : Fin 4 × Fin 2, ∑ d ∈ Dclass D c, ∑ d' ∈ Dclass D c,
        if d = d' then 0 else B d d') ≤ off := by
    have hpairs := sum_class_pairs_eq D classIdx
      (fun d d' => if d = d' then 0 else B d d')
    simp only [Dclass] at hpairs ⊢
    rw [hpairs]
    dsimp [off]
    apply Finset.sum_le_sum
    intro d hd
    apply Finset.sum_le_sum
    intro d' hd'
    by_cases h : d = d'
    · simp [h]
    · by_cases hc : classIdx d = classIdx d'
      · simp [h, hc]
      · simp [h, hc]
        dsimp [B]
        positivity
  have htotal : classTotal ≤ diag + off := by
    rw [hsplit, hdiag]
    linarith [hclass_off]
  calc (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (8 : ℝ) * classTotal := hclass
    _ ≤ (8 : ℝ) * (diag + off) := by
        apply mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ ≤ (32 : ℝ) * (diag + off) := by
        apply mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 32)
        have hB : ∀ d d' : ℤ, 0 ≤ B d d' := by
          intro d d'
          dsimp [B]
          positivity
        have hdiag_nonneg : 0 ≤ diag := by
          dsimp [diag]
          positivity
        have hoff_nonneg : 0 ≤ off := by
          dsimp [off]
          apply Finset.sum_nonneg
          intro d _
          apply Finset.sum_nonneg
          intro d' _
          by_cases h : d = d'
          · simp [h]
          · simp [h]
            exact hB d d'
        exact add_nonneg hdiag_nonneg hoff_nonneg


set_option maxHeartbeats 8000000 in
theorem prime_jacobi_second_moment_max_le
    (D : Finset ℤ) (w : ℤ → ℂ) (P S T : ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Squarefree d.natAbs)
    (hS : ∀ d ∈ D, ∀ d' ∈ D,
      1 ≤ (oddPartOf d * oddPartOf d') /
            (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 ∧
      (oddPartOf d * oddPartOf d') /
            (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 ≤ S)
    (hT : ∀ d ∈ D, ∀ d' ∈ D,
      (Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card ≤ T) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * ((((2 * P : ℕ) : ℝ) * ∑ d ∈ D, ‖w d‖ ^ 2)
        + (∑ d ∈ D, ‖w d‖) ^ 2 * (T : ℝ) *
            (2 * Real.sqrt (S : ℝ) * (1 + Real.log (S : ℝ)))) := by
  let H : ℝ := ((2 * P : ℕ) : ℝ)
  let diag : ℝ := ∑ d ∈ D, ‖w d‖ ^ 2
  let off : ℝ := ∑ d ∈ D, ∑ d' ∈ D,
    if d = d' then 0
    else ‖w d‖ * ‖w d'‖ *
      ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
      (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
          (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
        (1 + Real.log (((oddPartOf d * oddPartOf d') /
          (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ)))
  let M : ℝ := (T : ℝ) *
    (2 * Real.sqrt (S : ℝ) * (1 + Real.log (S : ℝ)))
  have hmain : (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2) ≤ (32 : ℝ) * (H * diag + off) := by
    simpa [H, diag, off] using prime_jacobi_second_moment_le D w P hD
  have hoff : off ≤ (∑ d ∈ D, ‖w d‖) ^ 2 * M := by
    dsimp [off]
    calc (∑ d ∈ D, ∑ d' ∈ D,
          if d = d' then 0
          else ‖w d‖ * ‖w d'‖ *
            ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
            (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
              (1 + Real.log (((oddPartOf d * oddPartOf d') /
                (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ))))
        ≤ ∑ d ∈ D, ∑ d' ∈ D, ‖w d‖ * ‖w d'‖ * M := by
          apply Finset.sum_le_sum
          intro d hd
          apply Finset.sum_le_sum
          intro d' hd'
          by_cases h : d = d'
          · simp [h]
            positivity
          · simp only [h, ite_false]
            dsimp [M]
            have hs := hS d hd d' hd'
            have hs1 : 1 ≤ (oddPartOf d * oddPartOf d') /
                (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 := hs.1
            have hsS : (oddPartOf d * oddPartOf d') /
                (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 ≤ S := hs.2
            have hspos : (0 : ℝ) <
                (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
            have hsqrt : Real.sqrt
                (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ)
                ≤ Real.sqrt (S : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hsS)
            have hlog : Real.log
                (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ)
                ≤ Real.log (S : ℝ) :=
              Real.log_le_log hspos (by exact_mod_cast hsS)
            have hlog_nonneg : 0 ≤ Real.log
                (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hs1)
            have hfac : 2 * Real.sqrt
                (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ) *
                (1 + Real.log (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ))
                ≤ 2 * Real.sqrt (S : ℝ) * (1 + Real.log (S : ℝ)) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
              · linarith
              · nlinarith [hlog_nonneg]
              · positivity
            have htau : ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ)
                ≤ (T : ℝ) := by
              exact_mod_cast hT d hd d' hd'
            have hfac2 : ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
                (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ) *
                  (1 + Real.log (((oddPartOf d * oddPartOf d') /
                    (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ)))
                ≤ (T : ℝ) * (2 * Real.sqrt (S : ℝ) *
                  (1 + Real.log (S : ℝ))) := by
              apply mul_le_mul htau hfac
              · positivity
              · positivity
            calc ‖w d‖ * ‖w d'‖ *
                  ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
                  (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                    (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ) *
                    (1 + Real.log (((oddPartOf d * oddPartOf d') /
                      (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ)))
                = (‖w d‖ * ‖w d'‖) *
                  (((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
                    (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                      (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ) *
                      (1 + Real.log (((oddPartOf d * oddPartOf d') /
                        (Nat.gcd (oddPartOf d) (oddPartOf d')) ^ 2 : ℕ) : ℝ)))) := by
                  ring
              _ ≤ (‖w d‖ * ‖w d'‖) *
                  ((T : ℝ) * (2 * Real.sqrt (S : ℝ) *
                    (1 + Real.log (S : ℝ)))) := by
                  apply mul_le_mul_of_nonneg_left hfac2
                  positivity
      _ = (∑ d ∈ D, ‖w d‖) ^ 2 * M := by
          rw [pow_two, Finset.sum_mul_sum]
          simp_rw [Finset.sum_mul]
  calc (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ D, w d * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * (H * diag + off) := hmain
    _ ≤ (32 : ℝ) * (H * diag + (∑ d ∈ D, ‖w d‖) ^ 2 * M) := by
        apply mul_le_mul_of_nonneg_left
        · linarith [hoff]
        · norm_num
    _ = (32 : ℝ) * ((((2 * P : ℕ) : ℝ) * ∑ d ∈ D, ‖w d‖ ^ 2)
        + (∑ d ∈ D, ‖w d‖) ^ 2 * (T : ℝ) *
            (2 * Real.sqrt (S : ℝ) * (1 + Real.log (S : ℝ)))) := by
        dsimp [H, diag, M]
        ring


noncomputable def bucketSupport (a b : ℤ) (X : ℕ) : Finset ℤ :=
  ((Finset.Icc (1 : ℤ) (X : ℤ)).image
    (fun x => squarefreeCore (curvePoly a b x))).erase 0

lemma bucketSupport_spec (a b : ℤ) (X : ℕ) :
    ∀ d ∈ bucketSupport a b X, d ≠ 0 ∧ Squarefree d.natAbs := by
  intro d hd
  simp only [bucketSupport, Finset.mem_erase, Finset.mem_image] at hd
  refine ⟨hd.1, ?_⟩
  obtain ⟨x, _hx, rfl⟩ := hd.2
  exact (Int.squarefree_natAbs).mpr
    (squareRoot_sq_mul_squarefreeCore (curvePoly a b x)).2

theorem curve_bucket_second_moment_le
    (a b : ℤ) (X P : ℕ) :
    (∑ p ∈ (Finset.Ico P (2 * P)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖∑ d ∈ bucketSupport a b X,
            (bucketWeight a b X d : ℂ) * (jacobiSym d p : ℂ)‖ ^ 2)
      ≤ (32 : ℝ) * ((((2 * P : ℕ) : ℝ) *
            ∑ d ∈ bucketSupport a b X, ‖(bucketWeight a b X d : ℂ)‖ ^ 2)
        + ∑ d ∈ bucketSupport a b X, ∑ d' ∈ bucketSupport a b X,
            if d = d' then 0
            else ‖(bucketWeight a b X d : ℂ)‖ * ‖(bucketWeight a b X d' : ℂ)‖ *
              ((Nat.gcd (oddPartOf d) (oddPartOf d')).divisors.card : ℝ) *
              (2 * Real.sqrt (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ) *
                (1 + Real.log (((oddPartOf d * oddPartOf d') /
                  (Nat.gcd (oddPartOf d) (oddPartOf d'))^2 : ℕ) : ℝ)))) := by
  exact prime_jacobi_second_moment_le (bucketSupport a b X)
    (fun d => (bucketWeight a b X d : ℂ)) P (bucketSupport_spec a b X)


end EllipticCoverage.M2SizeVarianceModel
