-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

Wrapper bridging TauCeti's `WeierstrassCurve.hasse_bound` to
`EllipticCoverage.M3HasseChebyshev.affPts`.
-/
module

public import Mathlib
public import EllipticCoverage.M3HasseChebyshev.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

@[expose] public section

namespace EllipticCoverage.M3HasseChebyshev

/-- Short Weierstrass model `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrass (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

lemma shortWeierstrass_Δ (p : ℕ) (a b : ZMod p) :
    (shortWeierstrass p a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma card_shortWeierstrass_eq_affPts (p : ℕ) [NeZero p] (a b : ZMod p) :
    Nat.card {P : ZMod p × ZMod p // (shortWeierstrass p a b).toAffine.Equation P.1 P.2} =
      (affPts p a b).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext P
  simp [shortWeierstrass, WeierstrassCurve.Affine.equation_iff, affPts]

/-- **Hasse's bound** for `affPts p a b`: for any prime `p` and short Weierstrass model
`y² = x³ + a x + b` over `𝔽_p` with nonzero discriminant `Δ = -16 (4 a³ + 27 b²) ≠ 0`,
`|#affPts(p, a, b) - p| ≤ 2 √p`. -/
theorem hasse_bound_affPts (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hΔ : (-16 * (4 * a ^ 3 + 27 * b ^ 2) : ZMod p) ≠ 0) :
    |((affPts p a b).card : ℝ) - (p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
  let W := shortWeierstrass p a b
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rwa [shortWeierstrass_Δ])⟩
  have hbound := WeierstrassCurve.hasse_bound W
  have hpt : Nat.card W.toAffine.Point = (affPts p a b).card + 1 := by
    rw [← W.pointCount_eq_card_point, WeierstrassCurve.pointCount_def,
      card_shortWeierstrass_eq_affPts]
  have hF : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hpt, hF] at hbound
  have hZ : (((affPts p a b).card : ℤ) - (p : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
    have : ((((affPts p a b).card + 1 : ℕ) : ℤ) - ((p : ℤ) + 1)) =
        ((affPts p a b).card : ℤ) - (p : ℤ) := by push_cast; ring
    rwa [this] at hbound
  have hR : (((affPts p a b).card : ℝ) - (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
    have hR0 : (((affPts p a b).card : ℝ) - (p : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hZ
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  exact abs_le_of_sq_le_sq hR (by positivity)

/-- Convenience corollary for `p ≠ 2` with `4 a³ + 27 b² ≠ 0` in `ZMod p`. -/
theorem hasse_bound_affPts_of_disc (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    |((affPts p a b).card : ℝ) - (p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
  apply hasse_bound_affPts p a b
  refine mul_ne_zero ?_ hdisc
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hp := (Fact.out : p.Prime)
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have h16 : (-16 : ZMod p) = -((2 : ZMod p) ^ 4) := by ring
  rw [h16]
  exact neg_ne_zero.mpr (pow_ne_zero 4 h2)

end EllipticCoverage.M3HasseChebyshev
