-- SPDX-License-Identifier: Apache-2.0
/-
SPDX-License-Identifier: Apache-2.0
-/
module

public import EllipticCoverage.M4Char0.BlockBoundsD456
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
open EllipticCoverage.M2SizeVarianceModel
open EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

namespace EllipticCoverage.M4Char0

set_option maxHeartbeats 4000000

lemma squarefree_eq_of_rat_sq_ratio (d₁ d₂ : ℤ) (q : ℚ)
    (hd₁ : Squarefree d₁.natAbs) (hd₂ : Squarefree d₂.natAbs)
    (hq : q ≠ 0) (heq : (d₁ : ℚ) = (d₂ : ℚ) * q ^ 2) :
    d₁ = d₂ := by
  have hclear : (d₁ : ℚ) * (q.den : ℚ) ^ 2 = (d₂ : ℚ) * (q.num : ℚ) ^ 2 := by
    have h := heq
    rw [← Rat.num_div_den q] at h
    field_simp at h
    linear_combination h
  have hint : d₁ * (q.den : ℤ) ^ 2 = d₂ * (q.num : ℤ) ^ 2 := by
    have h : ((d₁ * (q.den : ℤ) ^ 2 : ℤ) : ℚ) = ((d₂ * (q.num : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      exact hclear
    exact_mod_cast h
  have hnat : d₁.natAbs * q.den ^ 2 = d₂.natAbs * q.num.natAbs ^ 2 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := by
    rw [Nat.coprime_pow_left_iff (by norm_num), Nat.coprime_pow_right_iff (by norm_num)]
    exact q.reduced.symm
  have hden_sq_dvd : q.den ^ 2 ∣ d₂.natAbs := by
    have h : q.den ^ 2 ∣ d₂.natAbs * q.num.natAbs ^ 2 := by
      rw [hnat.symm]
      exact ⟨d₁.natAbs, Nat.mul_comm _ _⟩
    exact hcop.dvd_mul_right.mp h
  have hden_sq_dvd_den : q.den ^ 2 ∣ q.den :=
    Squarefree.pow_dvd_of_pow_dvd hd₂ hden_sq_dvd
  have hden1 : q.den = 1 := by
    have h : q.den ∣ 1 := by
      refine Nat.dvd_of_mul_dvd_mul_left q.den_pos ?_
      simpa [pow_two] using hden_sq_dvd_den
    exact Nat.dvd_one.mp h
  have hnat1 : d₁.natAbs = d₂.natAbs * q.num.natAbs ^ 2 := by
    rw [hden1] at hnat
    simpa using hnat
  have hnum_sq_dvd : q.num.natAbs ^ 2 ∣ d₁.natAbs := by
    rw [hnat1]
    exact dvd_mul_left _ _
  have hnum_sq_dvd_num : q.num.natAbs ^ 2 ∣ q.num.natAbs :=
    Squarefree.pow_dvd_of_pow_dvd hd₁ hnum_sq_dvd
  have hnum_ne : q.num.natAbs ≠ 0 := by
    intro h0
    apply hq
    have hnum0 : q.num = 0 := Int.natAbs_eq_zero.mp h0
    rw [← Rat.num_div_den q, hnum0]
    simp
  have hnum1 : q.num.natAbs = 1 := by
    have h : q.num.natAbs ∣ 1 := by
      refine Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hnum_ne) ?_
      simpa [pow_two] using hnum_sq_dvd_num
    exact Nat.dvd_one.mp h
  have hq2 : q ^ 2 = 1 := by
    have hqeq : q = (q.num : ℚ) := by
      rw [← Rat.num_div_den q, hden1]
      norm_num
    rcases Int.natAbs_eq_iff.mp hnum1 with h | h
    · rw [hqeq, h]; norm_num
    · rw [hqeq, h]; norm_num
  have hcast : (d₁ : ℚ) = (d₂ : ℚ) := by
    rw [heq, hq2, mul_one]
  exact_mod_cast hcast

/-- The slope of the chord/tangent joining two points whose ordinates lie in the same
quadratic squareclass is itself a rational multiple of the chosen square root. -/
lemma slope_eq_rat_mul_of_sameSquareclass (a b : ℤ)
    (x₁ x₂ : ℤ) (y₁ y₂ : Qbar)
    (h₁ : (CharZeroCurve a b).Nonsingular (x₁ : Qbar) y₁)
    (h₂ : (CharZeroCurve a b).Nonsingular (x₂ : Qbar) y₂)
    (hne : ¬((x₁ : Qbar) = (x₂ : Qbar) ∧
      y₁ = (CharZeroCurve a b).negY (x₂ : Qbar) y₂))
    (d : ℤ) (s : Qbar) (hs : s ^ 2 = (d : Qbar))
    (r₁ r₂ : ℚ) (hy₁ : y₁ = s * (r₁ : Qbar)) (hy₂ : y₂ = s * (r₂ : Qbar)) :
    ∃ q : ℚ, (CharZeroCurve a b).slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂ = s * (q : Qbar) := by
  classical
  set W : WeierstrassCurve.Affine Qbar := CharZeroCurve a b with hW
  by_cases hx : (x₁ : Qbar) = (x₂ : Qbar)
  · have hxZ : x₁ = x₂ := by exact_mod_cast hx
    have hYne : y₁ ≠ W.negY (x₂ : Qbar) y₂ := fun hy => hne ⟨hx, hy⟩
    have hyeq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hYne
    subst x₂
    rw [← hyeq] at h₂ hYne ⊢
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
    have hslope : W.slope (x₁ : Qbar) (x₁ : Qbar) y₁ y₁ =
        (3 * (x₁ : Qbar) ^ 2 + (a : Qbar)) / (2 * y₁) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne']
      simp [W, shortWeierstrass, WeierstrassCurve.Affine.negY]
      ring
    refine ⟨(3 * (x₁ : ℚ) ^ 2 + (a : ℚ)) / (2 * (d : ℚ) * r₁), ?_⟩
    rw [hslope, hy₁]
    have hcast : (((3 * (x₁ : ℚ) ^ 2 + (a : ℚ)) / (2 * (d : ℚ) * r₁) : ℚ) : Qbar)
        = (3 * (x₁ : Qbar) ^ 2 + (a : Qbar)) / (2 * (d : Qbar) * (r₁ : Qbar)) := by
      push_cast
      ring
    rw [hcast, show (d : Qbar) = s ^ 2 from hs.symm]
    field_simp [hs0, hr0]
  · have hxQ : (x₁ : Qbar) ≠ (x₂ : Qbar) := hx
    have hslope : W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂ =
        (y₁ - y₂) / ((x₁ : Qbar) - (x₂ : Qbar)) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ]
    refine ⟨(r₁ - r₂) / ((x₁ : ℚ) - (x₂ : ℚ)), ?_⟩
    rw [hslope, hy₁, hy₂]
    have hcast : (((r₁ - r₂) / ((x₁ : ℚ) - (x₂ : ℚ)) : ℚ) : Qbar)
        = ((r₁ : Qbar) - (r₂ : Qbar)) / ((x₁ : Qbar) - (x₂ : Qbar)) := by
      push_cast
      ring
    rw [hcast]
    have hxden : (x₁ : Qbar) - (x₂ : Qbar) ≠ 0 := sub_ne_zero.mpr hxQ
    field_simp

/-- If two points with integer abscissae and ordinates in a common squareclass sum to a
point with nonzero ordinate `y_T`, then `y_T` is a rational multiple of the chosen root. -/
lemma nonTwoTorsion_yCoord_sameSquareclass (a b : ℤ)
    (x₁ x₂ : ℤ) (y₁ y₂ x_T y_T : Qbar)
    (h₁ : (CharZeroCurve a b).Nonsingular (x₁ : Qbar) y₁)
    (h₂ : (CharZeroCurve a b).Nonsingular (x₂ : Qbar) y₂)
    (hT : (CharZeroCurve a b).Nonsingular x_T y_T)
    (hsum : WeierstrassCurve.Affine.Point.some (x₁ : Qbar) y₁ h₁ +
            WeierstrassCurve.Affine.Point.some (x₂ : Qbar) y₂ h₂ =
            WeierstrassCurve.Affine.Point.some x_T y_T hT)
    (d : ℤ) (_hd : d ≠ 0) (s : Qbar) (hs : s ^ 2 = (d : Qbar))
    (r₁ r₂ : ℚ) (hy₁ : y₁ = s * (r₁ : Qbar)) (hy₂ : y₂ = s * (r₂ : Qbar))
    (hyT : y_T ≠ 0) :
    ∃ qy : ℚ, y_T = s * (qy : Qbar) ∧ qy ≠ 0 := by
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
  have hx3 : W.addX (x₁ : Qbar) (x₂ : Qbar) (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) = x_T := by
    injection hsum' with hx _
  have hy3 : W.addY (x₁ : Qbar) (x₂ : Qbar) y₁ (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) = y_T := by
    injection hsum' with _ hy
  obtain ⟨ql, hql⟩ :=
    slope_eq_rat_mul_of_sameSquareclass a b x₁ x₂ y₁ y₂ h₁ h₂ hxy d s hs r₁ r₂ hy₁ hy₂
  have haddX : W.addX (x₁ : Qbar) (x₂ : Qbar) (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂)
      = (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) ^ 2 - (x₁ : Qbar) - (x₂ : Qbar) := by
    simp [W, shortWeierstrass, WeierstrassCurve.Affine.addX]
  have hxT : x_T = (d : Qbar) * (ql : Qbar) ^ 2 - (x₁ : Qbar) - (x₂ : Qbar) := by
    rw [← hx3, haddX, hql, mul_pow, hs]
  have haddY : W.addY (x₁ : Qbar) (x₂ : Qbar) y₁ (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂)
      = -(W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂ *
          (W.addX (x₁ : Qbar) (x₂ : Qbar) (W.slope (x₁ : Qbar) (x₂ : Qbar) y₁ y₂) -
            (x₁ : Qbar)) + y₁) := by
    simp [W, shortWeierstrass, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  set qy : ℚ := -(ql * (d * ql ^ 2 - (x₁ : ℚ) - (x₂ : ℚ) - (x₁ : ℚ)) + r₁) with hqy
  have hyT_eq : y_T = s * (qy : Qbar) := by
    rw [← hy3, haddY, haddX, hql, hy₁, mul_pow, hs]
    rw [hqy]
    push_cast
    ring
  refine ⟨qy, hyT_eq, ?_⟩
  intro h0
  apply hyT
  rw [hyT_eq, h0]
  ring

set_option maxHeartbeats 4000000 in
/-- For a filtered pair with common squareclass `d = squarefreeCore (curvePoly a b x₁)`,
the target ordinate squares to `d * qy^2` for some nonzero rational `qy`. -/
lemma yT_sq_squareclass (a b : ℤ)
    (x₁ x₂ : ℤ) (y₁ y₂ x_T y_T : Qbar)
    (h₁ : (CharZeroCurve a b).Nonsingular (x₁ : Qbar) y₁)
    (h₂ : (CharZeroCurve a b).Nonsingular (x₂ : Qbar) y₂)
    (hT : (CharZeroCurve a b).Nonsingular x_T y_T)
    (hsum : WeierstrassCurve.Affine.Point.some (x₁ : Qbar) y₁ h₁ +
            WeierstrassCurve.Affine.Point.some (x₂ : Qbar) y₂ h₂ =
            WeierstrassCurve.Affine.Point.some x_T y_T hT)
    (hdeq : squarefreeCore (curvePoly a b x₁) = squarefreeCore (curvePoly a b x₂))
    (hyT : y_T ≠ 0) :
    ∃ qy : ℚ, squarefreeCore (curvePoly a b x₁) ≠ 0 ∧
      y_T ^ 2 = ((squarefreeCore (curvePoly a b x₁) : ℚ) : Qbar) * (qy : Qbar) ^ 2 ∧
      qy ≠ 0 := by
  classical
  set z₁ : ℤ := curvePoly a b x₁ with hz₁def
  set z₂ : ℤ := curvePoly a b x₂ with hz₂def
  set d : ℤ := squarefreeCore z₁ with hddef
  have hd0 : d ≠ 0 := (squareRoot_sq_mul_squarefreeCore z₁).2.ne_zero
  have hcore₂ : squarefreeCore z₂ = d := hdeq.symm
  set r₁ : ℤ := squareRoot z₁ with hr₁def
  set r₂ : ℤ := squareRoot z₂ with hr₂def
  have hr₁ : ((r₁ : Qbar) ^ 2) * (d : Qbar) = (z₁ : Qbar) := by
    have h := (squareRoot_sq_mul_squarefreeCore z₁).1
    rw [← hr₁def, ← hddef] at h
    exact_mod_cast h
  have hr₂ : ((r₂ : Qbar) ^ 2) * (d : Qbar) = (z₂ : Qbar) := by
    have h := (squareRoot_sq_mul_squarefreeCore z₂).1
    rw [← hr₂def, hcore₂] at h
    exact_mod_cast h
  have hz₁ : (z₁ : Qbar) = (x₁ : Qbar) ^ 3 + (a : Qbar) * (x₁ : Qbar) + (b : Qbar) := by
    simp only [z₁, curvePoly]
    push_cast
    ring
  have hz₂ : (z₂ : Qbar) = (x₂ : Qbar) ^ 3 + (a : Qbar) * (x₂ : Qbar) + (b : Qbar) := by
    simp only [z₂, curvePoly]
    push_cast
    ring
  have hy₁_sq : y₁ ^ 2 = (z₁ : Qbar) := by
    rw [hz₁]
    exact (shortWeierstrass_equation (a : Qbar) (b : Qbar) (x₁ : Qbar) y₁).mp
      (by simpa [CharZeroCurve] using h₁.1)
  have hy₂_sq : y₂ ^ 2 = (z₂ : Qbar) := by
    rw [hz₂]
    exact (shortWeierstrass_equation (a : Qbar) (b : Qbar) (x₂ : Qbar) y₂).mp
      (by simpa [CharZeroCurve] using h₂.1)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d : Qbar) (by norm_num : 0 < 2)
  have hs' : s ^ 2 = (d : Qbar) := hs
  have hy₁_sq' : y₁ ^ 2 = (s * (r₁ : Qbar)) ^ 2 := by
    rw [hy₁_sq, ← hr₁, ← hs']
    ring
  have hy₂_sq' : y₂ ^ 2 = (s * (r₂ : Qbar)) ^ 2 := by
    rw [hy₂_sq, ← hr₂, ← hs']
    ring
  have hq₁ : ∃ q : ℚ, y₁ = s * (q : Qbar) := by
    rcases eq_or_eq_neg_of_sq_eq_sq y₁ (s * (r₁ : Qbar)) hy₁_sq' with h | h
    · exact ⟨r₁, by simpa using h⟩
    · exact ⟨-r₁, by rw [h]; push_cast; ring⟩
  have hq₂ : ∃ q : ℚ, y₂ = s * (q : Qbar) := by
    rcases eq_or_eq_neg_of_sq_eq_sq y₂ (s * (r₂ : Qbar)) hy₂_sq' with h | h
    · exact ⟨r₂, by simpa using h⟩
    · exact ⟨-r₂, by rw [h]; push_cast; ring⟩
  obtain ⟨p₁, hp₁⟩ := hq₁
  obtain ⟨p₂, hp₂⟩ := hq₂
  obtain ⟨qy, hqy_eq, hqy_ne⟩ :=
    nonTwoTorsion_yCoord_sameSquareclass a b x₁ x₂ y₁ y₂ x_T y_T h₁ h₂ hT hsum
      d hd0 s hs' p₁ p₂ hp₁ hp₂ hyT
  refine ⟨qy, hd0, ?_, hqy_ne⟩
  rw [hqy_eq, mul_pow, hs']
  push_cast
  ring

set_option maxHeartbeats 8000000 in
/-- **D5: non-two-torsion pair block bound.** -/
theorem card_pair_block_nonTwoTorsion_le (A B : ℤ) (_hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u X : ℕ) (x_T y_T : Qbar), 1 ≤ u → 1 ≤ X → u ^ 2 ≤ X →
      (hT : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular x_T y_T) →
      y_T ≠ 0 →
      ((((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter fun p =>
          ∃ (y₁ y₂ : Qbar)
            (h₁ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.1 : Qbar) y₁)
            (h₂ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.2 : Qbar) y₂),
            squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) ≠ 0 ∧
            squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) =
            squarefreeCore (p.2 ^ 3 + A * (u : ℤ) ^ 4 * p.2 + B * (u : ℤ) ^ 6) ∧
            WeierstrassCurve.Affine.Point.some (p.1 : Qbar) y₁ h₁ +
            WeierstrassCurve.Affine.Point.some (p.2 : Qbar) y₂ h₂ =
            WeierstrassCurve.Affine.Point.some x_T y_T hT).card : ℝ) ≤
        C * (X : ℝ) ^ ((1 : ℝ) / 2) := by
  let H₀ : ℝ := |(A : ℝ)| + |(B : ℝ)| + 1
  have hH₀ : 0 ≤ H₀ := by
    have := abs_nonneg (A : ℝ); have := abs_nonneg (B : ℝ); simp only [H₀]; linarith
  obtain ⟨C₁, hC₁pos, hC₁⟩ := EllipticCoverage.M4Bucket.bucketWeight_le_sqrt H₀ hH₀
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro u X x_T y_T hu hX huX hT hyT
  set a : ℤ := A * (u : ℤ) ^ 4 with ha
  set b : ℤ := B * (u : ℤ) ^ 6 with hb
  set F : Finset (ℤ × ℤ) :=
    (((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter fun p =>
      ∃ (y₁ y₂ : Qbar)
        (h₁ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.1 : Qbar) y₁)
        (h₂ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.2 : Qbar) y₂),
        squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) ≠ 0 ∧
        squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) =
        squarefreeCore (p.2 ^ 3 + A * (u : ℤ) ^ 4 * p.2 + B * (u : ℤ) ^ 6) ∧
        WeierstrassCurve.Affine.Point.some (p.1 : Qbar) y₁ h₁ +
        WeierstrassCurve.Affine.Point.some (p.2 : Qbar) y₂ h₂ =
        WeierstrassCurve.Affine.Point.some x_T y_T hT) with hFdef
  have hcore : ∀ p : ℤ × ℤ,
      (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) = curvePoly a b p.1 ∧
      (p.2 ^ 3 + A * (u : ℤ) ^ 4 * p.2 + B * (u : ℤ) ^ 6) = curvePoly a b p.2 := by
    intro p
    constructor <;> simp only [curvePoly] <;> rw [← ha, ← hb]
  have haX : |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 := by
    have huX' : (u : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast huX
    have h4 : (u : ℝ) ^ 4 ≤ (X : ℝ) ^ 2 := by
      calc (u : ℝ) ^ 4 = ((u : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) huX' 2
    have hcast_a : (a : ℝ) = (A : ℝ) * (u : ℝ) ^ 4 := by
      simp only [a]
      push_cast
      ring
    have hu4 : (0 : ℝ) ≤ (u : ℝ) ^ 4 := by positivity
    rw [hcast_a, abs_mul, abs_of_nonneg hu4]
    simp only [H₀]
    calc |(A : ℝ)| * (u : ℝ) ^ 4
        ≤ |(A : ℝ)| * (X : ℝ) ^ 2 := by gcongr
      _ ≤ (|(A : ℝ)| + |(B : ℝ)| + 1) * (X : ℝ) ^ 2 := by
          have hX2 : (0 : ℝ) ≤ (X : ℝ) ^ 2 := by positivity
          have hB0 : (0 : ℝ) ≤ |(B : ℝ)| := abs_nonneg _
          nlinarith
  have hbX : |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 := by
    have huX' : (u : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast huX
    have h6 : (u : ℝ) ^ 6 ≤ (X : ℝ) ^ 3 := by
      calc (u : ℝ) ^ 6 = ((u : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ (X : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) huX' 3
    have hcast_b : (b : ℝ) = (B : ℝ) * (u : ℝ) ^ 6 := by
      simp only [b]
      push_cast
      ring
    have hu6 : (0 : ℝ) ≤ (u : ℝ) ^ 6 := by positivity
    rw [hcast_b, abs_mul, abs_of_nonneg hu6]
    simp only [H₀]
    calc |(B : ℝ)| * (u : ℝ) ^ 6
        ≤ |(B : ℝ)| * (X : ℝ) ^ 3 := by gcongr
      _ ≤ (|(A : ℝ)| + |(B : ℝ)| + 1) * (X : ℝ) ^ 3 := by
          have hX3 : (0 : ℝ) ≤ (X : ℝ) ^ 3 := by positivity
          have hA0 : (0 : ℝ) ≤ |(A : ℝ)| := abs_nonneg _
          nlinarith
  have hgoal_eq : (F.card : ℝ) =
      ((((Finset.Icc (1 : ℤ) (X : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (X : ℤ))).filter fun p =>
          ∃ (y₁ y₂ : Qbar)
            (h₁ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.1 : Qbar) y₁)
            (h₂ : (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (p.2 : Qbar) y₂),
            squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) ≠ 0 ∧
            squarefreeCore (p.1 ^ 3 + A * (u : ℤ) ^ 4 * p.1 + B * (u : ℤ) ^ 6) =
            squarefreeCore (p.2 ^ 3 + A * (u : ℤ) ^ 4 * p.2 + B * (u : ℤ) ^ 6) ∧
            WeierstrassCurve.Affine.Point.some (p.1 : Qbar) y₁ h₁ +
            WeierstrassCurve.Affine.Point.some (p.2 : Qbar) y₂ h₂ =
            WeierstrassCurve.Affine.Point.some x_T y_T hT).card : ℝ) := by
    rw [hFdef]
  rw [← hgoal_eq]
  by_cases hF : F.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hF
    set d₀ : ℤ := squarefreeCore (curvePoly a b p₀.1) with hd₀def
    have hdconst : ∀ p ∈ F, squarefreeCore (curvePoly a b p.1) = d₀ := by
      intro p hp
      have hpP : ∃ (y₁ y₂ : Qbar)
          (h₁ : (CharZeroCurve a b).Nonsingular (p.1 : Qbar) y₁)
          (h₂ : (CharZeroCurve a b).Nonsingular (p.2 : Qbar) y₂),
          squarefreeCore (curvePoly a b p.1) ≠ 0 ∧
          squarefreeCore (curvePoly a b p.1) = squarefreeCore (curvePoly a b p.2) ∧
          WeierstrassCurve.Affine.Point.some (p.1 : Qbar) y₁ h₁ +
          WeierstrassCurve.Affine.Point.some (p.2 : Qbar) y₂ h₂ =
          WeierstrassCurve.Affine.Point.some x_T y_T hT := by
        have h := (Finset.mem_filter.mp hp).2
        simpa only [← ha, ← hb, curvePoly] using h
      obtain ⟨y₁, y₂, h₁, h₂, hdne, hdeq, hsum⟩ := hpP
      have hpP₀ : ∃ (y₁ y₂ : Qbar)
          (h₁ : (CharZeroCurve a b).Nonsingular (p₀.1 : Qbar) y₁)
          (h₂ : (CharZeroCurve a b).Nonsingular (p₀.2 : Qbar) y₂),
          squarefreeCore (curvePoly a b p₀.1) ≠ 0 ∧
          squarefreeCore (curvePoly a b p₀.1) = squarefreeCore (curvePoly a b p₀.2) ∧
          WeierstrassCurve.Affine.Point.some (p₀.1 : Qbar) y₁ h₁ +
          WeierstrassCurve.Affine.Point.some (p₀.2 : Qbar) y₂ h₂ =
          WeierstrassCurve.Affine.Point.some x_T y_T hT := by
        have h := (Finset.mem_filter.mp hp₀).2
        simpa only [← ha, ← hb, curvePoly] using h
      obtain ⟨y₁', y₂', h₁', h₂', hdne', hdeq', hsum'⟩ := hpP₀
      obtain ⟨qp, hpne, hpy, hqp⟩ :=
        yT_sq_squareclass a b p.1 p.2 y₁ y₂ x_T y_T h₁ h₂ hT hsum hdeq hyT
      obtain ⟨q₀, h₀ne, h₀y, hq₀⟩ :=
        yT_sq_squareclass a b p₀.1 p₀.2 y₁' y₂' x_T y_T h₁' h₂' hT hsum' hdeq' hyT
      have hsq : ((squarefreeCore (curvePoly a b p.1) : ℚ) : Qbar) * (qp : Qbar) ^ 2 =
          ((squarefreeCore (curvePoly a b p₀.1) : ℚ) : Qbar) * (q₀ : Qbar) ^ 2 := by
        rw [← hpy, h₀y]
      have hsqQ : (squarefreeCore (curvePoly a b p.1) : ℚ) * qp ^ 2 =
          (squarefreeCore (curvePoly a b p₀.1) : ℚ) * q₀ ^ 2 := by
        apply Rat.cast_injective (α := Qbar)
        push_cast
        exact hsq
      have hratio : (squarefreeCore (curvePoly a b p.1) : ℚ) =
          (squarefreeCore (curvePoly a b p₀.1) : ℚ) * (q₀ / qp) ^ 2 := by
        field_simp at hsqQ ⊢
        linarith [hsqQ]
      have hd₁ : Squarefree (squarefreeCore (curvePoly a b p.1)).natAbs :=
        Int.squarefree_natAbs.mpr (squareRoot_sq_mul_squarefreeCore _).2
      have hd₂ : Squarefree (squarefreeCore (curvePoly a b p₀.1)).natAbs :=
        Int.squarefree_natAbs.mpr (squareRoot_sq_mul_squarefreeCore _).2
      have hqratio : q₀ / qp ≠ 0 := div_ne_zero hq₀ hqp
      have := squarefree_eq_of_rat_sq_ratio _ _ (q₀ / qp) hd₁ hd₂ hqratio hratio
      simpa using this
    set Bset : Finset ℤ :=
      (Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun x => squarefreeCore (curvePoly a b x) = d₀) with hBsetdef
    have hBcard : Bset.card = bucketWeight a b X d₀ := by
      simp only [Bset, bucketWeight]
    have hmap : ∀ p ∈ F, p.1 ∈ Bset := by
      intro p hp
      have hmem := (Finset.mem_filter.mp hp).1
      have hI : p.1 ∈ Finset.Icc (1 : ℤ) (X : ℤ) := (Finset.mem_product.mp hmem).1
      simp only [Bset, Finset.mem_filter]
      exact ⟨hI, hdconst p hp⟩
    have hfiberle : ∀ x ∈ Bset, (F.filter (fun p => p.1 = x)).card ≤ 2 := by
      intro x hx
      set fib : Finset (ℤ × ℤ) := F.filter (fun p => p.1 = x) with hfibdef
      let Y1 : ℤ × ℤ → Qbar := fun p =>
        if h : p ∈ F then Classical.choose (Finset.mem_filter.mp h).2 else 0
      have hY1 : ∀ p (hp : p ∈ F), Y1 p = Classical.choose (Finset.mem_filter.mp hp).2 := by
        intro p hp
        exact dite_eq_left hp
      have hY1_sq : ∀ p (hp : p ∈ F), (Y1 p) ^ 2 = (curvePoly a b p.1 : Qbar) := by
        intro p hp
        obtain ⟨y₂, h₁, h₂, hdne, hdeq, hsum⟩ :=
          Classical.choose_spec (Finset.mem_filter.mp hp).2
        have hYZ : Y1 p = Classical.choose (Finset.mem_filter.mp hp).2 := hY1 p hp
        rw [hYZ]
        have hz : (curvePoly a b p.1 : Qbar) =
            (p.1 : Qbar) ^ 3 + (a : Qbar) * (p.1 : Qbar) + (b : Qbar) := by
          simp only [curvePoly]; push_cast; ring
        rw [hz]
        exact (shortWeierstrass_equation (a : Qbar) (b : Qbar) (p.1 : Qbar)
          (Classical.choose (Finset.mem_filter.mp hp).2)).mp
          (by simpa only [CharZeroCurve, ← ha, ← hb] using h₁.1)
      by_cases hne : fib.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hp₀F : p₀ ∈ F := (Finset.mem_filter.mp hp₀).1
        have hx₀ : p₀.1 = x := (Finset.mem_filter.mp hp₀).2
        set aY : Qbar := Y1 p₀ with haYdef
        have haY_sq : aY ^ 2 = (curvePoly a b x : Qbar) := by
          rw [haYdef, hY1_sq p₀ hp₀F, hx₀]
        have hinj : Set.InjOn Y1 ↑fib := by
          intro p hp_fib q hq_fib hYeq
          have hpF : p ∈ F := (Finset.mem_filter.mp hp_fib).1
          have hqF : q ∈ F := (Finset.mem_filter.mp hq_fib).1
          have hpx : p.1 = x := (Finset.mem_filter.mp hp_fib).2
          have hqx : q.1 = x := (Finset.mem_filter.mp hq_fib).2
          have hpxQ : (p.1 : Qbar) = (x : Qbar) := by exact_mod_cast hpx
          have hqxQ : (q.1 : Qbar) = (x : Qbar) := by exact_mod_cast hqx
          obtain ⟨y₂p, h₁p, h₂p, _, _, hsum_p⟩ :=
            Classical.choose_spec (Finset.mem_filter.mp hpF).2
          obtain ⟨y₂q, h₁q, h₂q, _, _, hsum_q⟩ :=
            Classical.choose_spec (Finset.mem_filter.mp hqF).2
          have hYeq' : Classical.choose (Finset.mem_filter.mp hpF).2 =
              Classical.choose (Finset.mem_filter.mp hqF).2 := by
            rw [← hY1 p hpF, ← hY1 q hqF]
            exact hYeq
          have hP1 : WeierstrassCurve.Affine.Point.some (p.1 : Qbar)
                (Classical.choose (Finset.mem_filter.mp hpF).2) h₁p =
              WeierstrassCurve.Affine.Point.some (q.1 : Qbar)
                (Classical.choose (Finset.mem_filter.mp hqF).2) h₁q := by
            rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hpxQ.trans hqxQ.symm, hYeq'⟩
          have heq_sum : WeierstrassCurve.Affine.Point.some (p.1 : Qbar)
                (Classical.choose (Finset.mem_filter.mp hpF).2) h₁p +
              WeierstrassCurve.Affine.Point.some (p.2 : Qbar) y₂p h₂p =
              WeierstrassCurve.Affine.Point.some (q.1 : Qbar)
                (Classical.choose (Finset.mem_filter.mp hqF).2) h₁q +
              WeierstrassCurve.Affine.Point.some (q.2 : Qbar) y₂q h₂q := by
            rw [hsum_p, hsum_q]
          rw [hP1] at heq_sum
          have hP2 := add_left_cancel heq_sum
          have hx2 : (p.2 : Qbar) = (q.2 : Qbar) := by
            rw [WeierstrassCurve.Affine.Point.some.injEq] at hP2
            exact hP2.1
          have hx2Z : p.2 = q.2 := by exact_mod_cast hx2
          exact Prod.ext (hpx.trans hqx.symm) hx2Z
        have hsub : fib.image Y1 ⊆ ({aY, -aY} : Finset Qbar) := by
          intro y hy
          obtain ⟨p, hp_fib, rfl⟩ := Finset.mem_image.mp hy
          have hpF : p ∈ F := (Finset.mem_filter.mp hp_fib).1
          have hpx : p.1 = x := (Finset.mem_filter.mp hp_fib).2
          have hpy : (Y1 p) ^ 2 = (curvePoly a b x : Qbar) := by
            rw [hY1_sq p hpF, hpx]
          have hsq : (Y1 p) ^ 2 = aY ^ 2 := by rw [hpy, haY_sq]
          rcases eq_or_eq_neg_of_sq_eq_sq (Y1 p) aY hsq with h | h
          · rw [h]; simp
          · rw [h]; simp
        have hcard : fib.card = (fib.image Y1).card :=
          (Finset.card_image_of_injOn hinj).symm
        have h2 : (fib.image Y1).card ≤ 2 := by
          calc (fib.image Y1).card ≤ ({aY, -aY} : Finset Qbar).card :=
                Finset.card_le_card hsub
            _ ≤ 2 := by
                have h := Finset.card_insert_le aY ({-aY} : Finset Qbar)
                simp at h ⊢
                omega
        rw [hcard]; exact h2
      · have hempty : fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty]; simp
    have hsplit : F.card = ∑ x ∈ Bset, (F.filter (fun p => p.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    have hle : F.card ≤ ∑ x ∈ Bset, 2 := by
      rw [hsplit]
      exact Finset.sum_le_sum hfiberle
    have hsum2 : (∑ x ∈ Bset, (2 : ℕ)) = 2 * Bset.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcardle : F.card ≤ 2 * bucketWeight a b X d₀ := by
      calc F.card ≤ ∑ x ∈ Bset, 2 := hle
        _ = 2 * Bset.card := hsum2
        _ = 2 * bucketWeight a b X d₀ := by rw [hBcard]
    have hd₀ne : d₀ ≠ 0 := (squareRoot_sq_mul_squarefreeCore (curvePoly a b p₀.1)).2.ne_zero
    have hw := hC₁ X a b d₀ hX haX hbX hd₀ne
    have hcastle : (F.card : ℝ) ≤ 2 * (bucketWeight a b X d₀ : ℝ) := by
      exact_mod_cast hcardle
    calc (F.card : ℝ) ≤ 2 * (bucketWeight a b X d₀ : ℝ) := hcastle
      _ ≤ 2 * (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) := by linarith [hw]
      _ = (2 * C₁) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
  · have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    rw [hF0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity


private lemma fiber_card_le
    (a b : ℤ) (X n : ℕ) (T : Finset (CharZeroCurve a b).Point) (d : ℤ)
    (_hd : d ≠ 0)
    (F : Finset (Fin (n + 1) → ℤ))
    (hF : ∀ x ∈ F,
      (∀ i, x i ∈ Finset.Icc (1 : ℤ) (X : ℤ)) ∧
      (∀ i, squarefreeCore (curvePoly a b (x i)) = d) ∧
      ∃ (y : Fin (n + 1) → Qbar)
        (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)),
        (∑ i, WeierstrassCurve.Affine.Point.some (x i : Qbar) (y i) (hns i)) ∈ T) :
    F.card ≤ bucketWeight a b X d ^ n * 2 ^ n * T.card := by
  classical
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d : Qbar) (by norm_num : (0 : ℕ) < 2)
  let yOf : (x : Fin (n + 1) → ℤ) → x ∈ F → Fin (n + 1) → Qbar :=
    fun x hx => Classical.choose (hF x hx).2.2
  let hnsOf : (x : Fin (n + 1) → ℤ) → (hx : x ∈ F) →
      ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (yOf x hx i) :=
    fun x hx i => Classical.choose (Classical.choose_spec (hF x hx).2.2) i
  have hyform : ∀ (x : Fin (n + 1) → ℤ) (hx : x ∈ F) (i : Fin (n + 1)),
      yOf x hx i = s * ((squareRoot (curvePoly a b (x i)) : ℤ) : Qbar) ∨
      yOf x hx i = -(s * ((squareRoot (curvePoly a b (x i)) : ℤ) : Qbar)) := by
    intro x hx i
    have hns := hnsOf x hx i
    have hpoly : (yOf x hx i) ^ 2 = ((curvePoly a b (x i) : ℤ) : Qbar) := by
      have h1 : (yOf x hx i) ^ 2 =
          (x i : Qbar) ^ 3 + (a : Qbar) * (x i : Qbar) + (b : Qbar) := by
        have heq : (CharZeroCurve a b).Equation (x i : Qbar) (yOf x hx i) := hns.1
        have h2 := (shortWeierstrass_equation (a : Qbar) (b : Qbar) (x i : Qbar)
          (yOf x hx i)).mp (by simpa only [CharZeroCurve] using heq)
        simpa using h2
      have h3 : ((curvePoly a b (x i) : ℤ) : Qbar) =
          (x i : Qbar) ^ 3 + (a : Qbar) * (x i : Qbar) + (b : Qbar) := by
        simp only [curvePoly]; push_cast; ring
      rw [h3]; exact h1
    have hcommon := (hF x hx).2.1 i
    have hsp := (squareRoot_sq_mul_squarefreeCore (curvePoly a b (x i))).1
    rw [hcommon] at hsp
    have hcast : (((squareRoot (curvePoly a b (x i)) : ℤ)) : Qbar) ^ 2 * (d : Qbar) =
        ((curvePoly a b (x i) : ℤ) : Qbar) := by
      exact_mod_cast hsp
    have hsq : (yOf x hx i) ^ 2 =
        (s * ((squareRoot (curvePoly a b (x i)) : ℤ) : Qbar)) ^ 2 := by
      calc (yOf x hx i) ^ 2 = ((curvePoly a b (x i) : ℤ) : Qbar) := hpoly
        _ = (((squareRoot (curvePoly a b (x i)) : ℤ)) : Qbar) ^ 2 * (d : Qbar) :=
            hcast.symm
        _ = (s * ((squareRoot (curvePoly a b (x i)) : ℤ) : Qbar)) ^ 2 := by
            rw [mul_pow, hs]; ring
    exact eq_or_eq_neg_of_sq_eq_sq _ _ hsq
  let B : Finset ℤ :=
    (Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun z => squarefreeCore (curvePoly a b z) = d)
  have hBcard : B.card = bucketWeight a b X d := rfl
  let Pref : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => B)
  let Signs : Finset (Fin n → Bool) := Finset.univ
  let tgt : Finset (((Fin n → ℤ) × (Fin n → Bool)) × (CharZeroCurve a b).Point) :=
    (Pref ×ˢ Signs) ×ˢ T
  let Φ : (Fin (n + 1) → ℤ) →
      (((Fin n → ℤ) × (Fin n → Bool)) × (CharZeroCurve a b).Point) :=
    fun x => if h : x ∈ F then
      (((fun j : Fin n => x (Fin.castSucc j)),
        (fun j : Fin n => decide (yOf x h (Fin.castSucc j) =
          s * ((squareRoot (curvePoly a b (x (Fin.castSucc j))) : ℤ) : Qbar)))),
       (∑ i, WeierstrassCurve.Affine.Point.some (x i : Qbar) (yOf x h i) (hnsOf x h i)))
    else (((fun _ => 0), (fun _ => false)), 0)
  have hΦmem : ∀ x ∈ F, Φ x ∈ tgt := by
    intro x hx
    have hIcc := (hF x hx).1
    have hcom := (hF x hx).2.1
    have hsum := (Classical.choose_spec (Classical.choose_spec (hF x hx).2.2))
    dsimp only [Φ]
    rw [dite_eq_left hx]
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · exact Fintype.mem_piFinset.mpr (fun j => Finset.mem_filter.mpr ⟨hIcc _, hcom _⟩)
    · exact hsum
  have hinj : Set.InjOn Φ (↑F : Set (Fin (n + 1) → ℤ)) := by
    intro x hx x' hx' hEq
    replace hx : x ∈ F := by simpa using hx
    replace hx' : x' ∈ F := by simpa using hx'
    dsimp only [Φ] at hEq
    rw [dite_eq_left hx, dite_eq_left hx'] at hEq
    obtain ⟨hpre, hT0⟩ := Prod.ext_iff.mp hEq
    obtain ⟨hpref, hsign⟩ := Prod.ext_iff.mp hpre
    have hyj : ∀ j : Fin n,
        yOf x hx (Fin.castSucc j) = yOf x' hx' (Fin.castSucc j) := by
      intro j
      have hxj : x (Fin.castSucc j) = x' (Fin.castSucc j) := congrFun hpref j
      have hiff : (yOf x hx (Fin.castSucc j) =
            s * ((squareRoot (curvePoly a b (x (Fin.castSucc j))) : ℤ) : Qbar)) ↔
          (yOf x' hx' (Fin.castSucc j) =
            s * ((squareRoot (curvePoly a b (x' (Fin.castSucc j))) : ℤ) : Qbar)) :=
        decide_eq_decide.mp (congrFun hsign j)
      by_cases hp : yOf x hx (Fin.castSucc j) =
          s * ((squareRoot (curvePoly a b (x (Fin.castSucc j))) : ℤ) : Qbar)
      · have hq := hiff.mp hp
        rw [hp, hq, hxj]
      · have hq : ¬ (yOf x' hx' (Fin.castSucc j) =
            s * ((squareRoot (curvePoly a b (x' (Fin.castSucc j))) : ℤ) : Qbar)) :=
          fun h => hp (hiff.mpr h)
        rcases hyform x hx (Fin.castSucc j) with h1 | h1
        · exact absurd h1 hp
        · rcases hyform x' hx' (Fin.castSucc j) with h2 | h2
          · exact absurd h2 hq
          · rw [h1, h2, hxj]
    have hprefP : (∑ j : Fin n, WeierstrassCurve.Affine.Point.some
          (x (Fin.castSucc j) : Qbar) (yOf x hx (Fin.castSucc j))
          (hnsOf x hx (Fin.castSucc j))) =
        ∑ j : Fin n, WeierstrassCurve.Affine.Point.some
          (x' (Fin.castSucc j) : Qbar) (yOf x' hx' (Fin.castSucc j))
          (hnsOf x' hx' (Fin.castSucc j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨congrArg (fun z : ℤ => (z : Qbar)) (congrFun hpref j), hyj j⟩
    have hT0' : (∑ j : Fin n, WeierstrassCurve.Affine.Point.some
          (x (Fin.castSucc j) : Qbar) (yOf x hx (Fin.castSucc j))
          (hnsOf x hx (Fin.castSucc j))) +
          WeierstrassCurve.Affine.Point.some (x (Fin.last n) : Qbar)
            (yOf x hx (Fin.last n)) (hnsOf x hx (Fin.last n)) =
        (∑ j : Fin n, WeierstrassCurve.Affine.Point.some
          (x' (Fin.castSucc j) : Qbar) (yOf x' hx' (Fin.castSucc j))
          (hnsOf x' hx' (Fin.castSucc j))) +
          WeierstrassCurve.Affine.Point.some (x' (Fin.last n) : Qbar)
            (yOf x' hx' (Fin.last n)) (hnsOf x' hx' (Fin.last n)) := by
      simpa only [Fin.sum_univ_castSucc] using hT0
    rw [hprefP] at hT0'
    have hlast : WeierstrassCurve.Affine.Point.some (x (Fin.last n) : Qbar)
        (yOf x hx (Fin.last n)) (hnsOf x hx (Fin.last n)) =
        WeierstrassCurve.Affine.Point.some (x' (Fin.last n) : Qbar)
          (yOf x' hx' (Fin.last n)) (hnsOf x' hx' (Fin.last n)) :=
      add_left_cancel hT0'
    have hxlast : x (Fin.last n) = x' (Fin.last n) := by
      have hcoord : (x (Fin.last n) : Qbar) = (x' (Fin.last n) : Qbar) := by
        rw [WeierstrassCurve.Affine.Point.some.injEq] at hlast
        exact hlast.1
      exact_mod_cast hcoord
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congrFun hpref j
    · exact hxlast
  have hcard := Finset.card_le_card_of_injOn (f := Φ) (s := F) (t := tgt) hΦmem hinj
  calc F.card ≤ tgt.card := hcard
    _ = bucketWeight a b X d ^ n * 2 ^ n * T.card := by
        dsimp only [tgt, Pref, Signs]
        rw [Finset.card_product, Finset.card_product]
        rw [Fintype.card_piFinset_const, hBcard]
        rw [Finset.card_univ, Fintype.card_pi_const]
        simp [Fintype.card_bool]


private lemma bucketWeight_le_large_d
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (X : ℕ) (a b d : ℤ), 1 ≤ X →
        |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 → |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 → d ≠ 0 →
        (X : ℝ) ^ ((1 : ℝ) / 3) < |(d : ℝ)| →
        (bucketWeight a b X d : ℝ) ≤ K * (X : ℝ) ^ ((65 : ℝ) / 144) := by
  obtain ⟨C, hC, hccdn⟩ := EllipticCoverage.M4Bucket.bucket_card_le_ccdn H₀ hH₀
  refine ⟨576 * C, by positivity, ?_⟩
  intro X a b d hX ha hb hd hd_gt
  let S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (1 : ℤ) (X : ℤ)).filter (fun x =>
      squarefreeCore (curvePoly a b x) = d)).image
      (fun x => (x, squareRoot (curvePoly a b x)))
  have hS_card : S.card = bucketWeight a b X d := by
    rw [bucketWeight]
    dsimp [S]
    rw [Finset.card_image_of_injective]
    intro x1 x2 h
    exact (Prod.ext_iff.mp h).1
  have hS_curve : ∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0 := by
    intro q hq
    dsimp [S] at hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hxcore⟩ := Finset.mem_filter.mp hx
    have hspec := (squareRoot_sq_mul_squarefreeCore (curvePoly a b x)).1
    rw [hxcore] at hspec
    have hcurve : curvePoly a b x = squareRoot (curvePoly a b x) ^ 2 * d := hspec.symm
    rw [mul_comm] at hcurve
    dsimp [curvePoly] at hcurve
    dsimp [curvePoly]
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
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hbase := hccdn (X : ℝ) a b d S hX1 ha hb hd hS_curve hS_xs
  rw [hS_card] at hbase
  have hd6 : (X : ℝ) ^ ((1 : ℝ) / 18) ≤ |(d : ℝ)| ^ ((1 : ℝ) / 6) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hd_gt.le
      (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_mul hXpos.le] at h1
    norm_num at h1
    exact h1
  have hterm1 : (X : ℝ) ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) ≤
      (X : ℝ) ^ ((4 : ℝ) / 9) := by
    calc (X : ℝ) ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6)
        ≤ (X : ℝ) ^ ((1 : ℝ) / 2) / (X : ℝ) ^ ((1 : ℝ) / 18) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hXpos.le _)
            (Real.rpow_pos_of_pos hXpos _) hd6
      _ = (X : ℝ) ^ ((4 : ℝ) / 9) := by
          rw [← Real.rpow_sub hXpos]; norm_num
  have hterm2 : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) ^ ((4 : ℝ) / 9) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hlog_le : Real.log (2 * (X : ℝ)) ≤ 288 * (X : ℝ) ^ ((1 : ℝ) / 144) := by
    have h := EllipticCoverage.M4Bucket.log_le_rpow_div (2 * (X : ℝ)) (1 / 144)
      (by linarith) (by norm_num)
    have h2 : (2 * (X : ℝ)) ^ ((1 : ℝ) / 144) =
        (2 : ℝ) ^ ((1 : ℝ) / 144) * (X : ℝ) ^ ((1 : ℝ) / 144) :=
      Real.mul_rpow (by norm_num) hXpos.le
    have h2le : (2 : ℝ) ^ ((1 : ℝ) / 144) ≤ 2 := by
      simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) / 144 ≤ 1))
    calc Real.log (2 * (X : ℝ))
        ≤ (2 * (X : ℝ)) ^ ((1 : ℝ) / 144) / (1 / 144) := h
      _ = 144 * ((2 : ℝ) ^ ((1 : ℝ) / 144) * (X : ℝ) ^ ((1 : ℝ) / 144)) := by
          rw [h2]; norm_num; ring
      _ ≤ 144 * (2 * (X : ℝ) ^ ((1 : ℝ) / 144)) := by
          gcongr
      _ = 288 * (X : ℝ) ^ ((1 : ℝ) / 144) := by ring
  calc (bucketWeight a b X d : ℝ)
      ≤ C * ((X : ℝ) ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) +
          (X : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (2 * (X : ℝ)) := hbase
    _ ≤ (C * (2 * (X : ℝ) ^ ((4 : ℝ) / 9))) *
          (288 * (X : ℝ) ^ ((1 : ℝ) / 144)) := by
          have hsum : (X : ℝ) ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) +
              (X : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 9) := by
            linarith
          have h1 : C * ((X : ℝ) ^ ((1 : ℝ) / 2) / |(d : ℝ)| ^ ((1 : ℝ) / 6) +
              (X : ℝ) ^ ((1 : ℝ) / 3)) ≤ C * (2 * (X : ℝ) ^ ((4 : ℝ) / 9)) :=
            mul_le_mul_of_nonneg_left hsum hC.le
          have hlog0 : 0 ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_nonneg (by linarith)
          have hright : 0 ≤ C * (2 * (X : ℝ) ^ ((4 : ℝ) / 9)) := by positivity
          exact mul_le_mul h1 hlog_le hlog0 hright
    _ = (576 * C) * ((X : ℝ) ^ ((4 : ℝ) / 9) *
          (X : ℝ) ^ ((1 : ℝ) / 144)) := by ring
    _ = (576 * C) * (X : ℝ) ^ ((65 : ℝ) / 144) := by
          rw [← Real.rpow_add hXpos]; norm_num

theorem card_large_block_le (A B : ℤ) (_hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u X s : ℕ)
      (T : Finset (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point),
      1 ≤ u → 1 ≤ X → u ^ 2 ≤ X → 3 ≤ s →
      (((Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun x =>
          (∀ i j : Fin s,
            squarefreeCore (x i ^ 3 + A * (u : ℤ) ^ 4 * x i + B * (u : ℤ) ^ 6) =
            squarefreeCore (x j ^ 3 + A * (u : ℤ) ^ 4 * x j + B * (u : ℤ) ^ 6)) ∧
          ∃ (y : Fin s → Qbar)
            (hns : ∀ i, (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular (x i : Qbar) (y i)),
            (∑ i : Fin s, WeierstrassCurve.Affine.Point.some (x i : Qbar) (y i) (hns i)) ∈ T).card : ℝ) ≤
        C ^ s * ((T.card : ℝ) + 1) * (X : ℝ) ^ ((s : ℝ) / 2 - 1 / 24) := by
  classical
  let H₀ : ℝ := |(A : ℝ)| + |(B : ℝ)| + 1
  have hH₀ : 0 ≤ H₀ := by
    have hA : (0 : ℝ) ≤ |(A : ℝ)| := abs_nonneg _
    have hB : (0 : ℝ) ≤ |(B : ℝ)| := abs_nonneg _
    simp only [H₀]; linarith
  obtain ⟨C₁, hC₁pos, hC₁⟩ := EllipticCoverage.M4Bucket.bucketWeight_le_sqrt H₀ hH₀
  obtain ⟨K, hKpos, hK⟩ := bucketWeight_le_large_d H₀ hH₀
  let C : ℝ := max 4 (max (4 * C₁) (4 * K))
  have hC4 : (4 : ℝ) ≤ C := le_max_left _ _
  have hC1C : 4 * C₁ ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC : 4 * K ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, by linarith, ?_⟩
  intro u X s T hu hX huX hs
  obtain ⟨n, hn⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [hn] at hs ⊢
  clear hn
  clear s
  have hn2 : 2 ≤ n := by omega
  let a : ℤ := A * (u : ℤ) ^ 4
  have ha : a = A * (u : ℤ) ^ 4 := rfl
  let b : ℤ := B * (u : ℤ) ^ 6
  have hb : b = B * (u : ℤ) ^ 6 := rfl
  have haX : |(a : ℝ)| ≤ H₀ * (X : ℝ) ^ 2 := by
    have huX' : (u : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast huX
    have h4 : (u : ℝ) ^ 4 ≤ (X : ℝ) ^ 2 := by
      calc (u : ℝ) ^ 4 = ((u : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) huX' 2
    have hcast_a : (a : ℝ) = (A : ℝ) * (u : ℝ) ^ 4 := by
      simp only [a]; push_cast; ring
    have hu4 : (0 : ℝ) ≤ (u : ℝ) ^ 4 := by positivity
    rw [hcast_a, abs_mul, abs_of_nonneg hu4]
    simp only [H₀]
    calc |(A : ℝ)| * (u : ℝ) ^ 4
        ≤ |(A : ℝ)| * (X : ℝ) ^ 2 := by gcongr
      _ ≤ (|(A : ℝ)| + |(B : ℝ)| + 1) * (X : ℝ) ^ 2 := by
          have hX2 : (0 : ℝ) ≤ (X : ℝ) ^ 2 := by positivity
          have hB0 : (0 : ℝ) ≤ |(B : ℝ)| := abs_nonneg _
          nlinarith
  have hbX : |(b : ℝ)| ≤ H₀ * (X : ℝ) ^ 3 := by
    have huX' : (u : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast huX
    have h6 : (u : ℝ) ^ 6 ≤ (X : ℝ) ^ 3 := by
      calc (u : ℝ) ^ 6 = ((u : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ (X : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) huX' 3
    have hcast_b : (b : ℝ) = (B : ℝ) * (u : ℝ) ^ 6 := by
      simp only [b]; push_cast; ring
    have hu6 : (0 : ℝ) ≤ (u : ℝ) ^ 6 := by positivity
    rw [hcast_b, abs_mul, abs_of_nonneg hu6]
    simp only [H₀]
    calc |(B : ℝ)| * (u : ℝ) ^ 6
        ≤ |(B : ℝ)| * (X : ℝ) ^ 3 := by gcongr
      _ ≤ (|(A : ℝ)| + |(B : ℝ)| + 1) * (X : ℝ) ^ 3 := by
          have hX3 : (0 : ℝ) ≤ (X : ℝ) ^ 3 := by positivity
          have hA0 : (0 : ℝ) ≤ |(A : ℝ)| := abs_nonneg _
          nlinarith
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let f : (Fin (n + 1) → ℤ) → ℤ :=
    fun x => squarefreeCore (curvePoly a b (x i0))
  let G : Finset (Fin (n + 1) → ℤ) :=
    (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (1 : ℤ) (X : ℤ)).filter fun x =>
      (∀ i j : Fin (n + 1),
        squarefreeCore (x i ^ 3 + A * (u : ℤ) ^ 4 * x i + B * (u : ℤ) ^ 6) =
        squarefreeCore (x j ^ 3 + A * (u : ℤ) ^ 4 * x j + B * (u : ℤ) ^ 6)) ∧
      ∃ (y : Fin (n + 1) → Qbar)
        (hns : ∀ i, (CharZeroCurve (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Nonsingular
          (x i : Qbar) (y i)),
        (∑ i : Fin (n + 1), WeierstrassCurve.Affine.Point.some (x i : Qbar) (y i) (hns i)) ∈ T
  have hexp : ((((n + 1 : ℕ) : ℝ)) / 2 - 1 / 24) = (n : ℝ) / 2 + 11 / 24 := by
    push_cast; ring
  rw [hexp]
  have hcurve : ∀ z : ℤ,
      z ^ 3 + A * (u : ℤ) ^ 4 * z + B * (u : ℤ) ^ 6 = curvePoly a b z := by
    intro z
    simp only [curvePoly, ha, hb]
  have hG_pair : ∀ x ∈ G, ∀ i j : Fin (n + 1),
      squarefreeCore (curvePoly a b (x i)) = squarefreeCore (curvePoly a b (x j)) := by
    intro x hx i j
    obtain ⟨_, hxcond⟩ := Finset.mem_filter.mp hx
    simpa only [hcurve] using hxcond.1 i j
  have hG_exists : ∀ x ∈ G,
      ∃ (y : Fin (n + 1) → Qbar)
        (hns : ∀ i, (CharZeroCurve a b).Nonsingular (x i : Qbar) (y i)),
        (∑ i : Fin (n + 1), WeierstrassCurve.Affine.Point.some (x i : Qbar) (y i) (hns i)) ∈ T := by
    intro x hx
    obtain ⟨_, hxcond⟩ := Finset.mem_filter.mp hx
    simpa only [ha, hb] using hxcond.2
  set S : Finset ℤ := bucketSupport a b X
  have hmap : (G : Set (Fin (n + 1) → ℤ)).MapsTo f S := by
    intro x hx
    obtain ⟨hxpi, _⟩ := Finset.mem_filter.mp hx
    have hxIcc : x i0 ∈ Finset.Icc (1 : ℤ) (X : ℤ) := Fintype.mem_piFinset.mp hxpi i0
    have hne : squarefreeCore (curvePoly a b (x i0)) ≠ 0 :=
      (squareRoot_sq_mul_squarefreeCore (curvePoly a b (x i0))).2.ne_zero
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨x i0, hxIcc, rfl⟩⟩
  have hGcard : (G.card : ℝ) = ∑ d ∈ S, ((G.filter (fun x => f x = d)).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := G) (t := S) hmap
    rw [h]
    push_cast
    rfl
  have hfib : ∀ d ∈ S, ((G.filter (fun x => f x = d)).card : ℝ) ≤
      (bucketWeight a b X d : ℝ) ^ n * (2 : ℝ) ^ n * (T.card : ℝ) := by
    intro d hd
    have hdne : d ≠ 0 := (bucketSupport_spec a b X d hd).1
    have hle := fiber_card_le a b X n T d hdne (G.filter (fun x => f x = d)) (by
      intro x hx
      obtain ⟨hxG, hfx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxpi, _⟩ := Finset.mem_filter.mp hxG
      refine ⟨Fintype.mem_piFinset.mp hxpi, ?_, hG_exists x hxG⟩
      intro i
      exact (hG_pair x hxG i i0).trans hfx)
    exact_mod_cast hle
  let M : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
  have hMle : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
    Nat.floor_le (by positivity)
  have hMlt : (X : ℝ) ^ ((1 : ℝ) / 3) < (M : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hX13 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow hX1 (by norm_num)
  have hsmall_card : ((S.filter (fun d => d.natAbs ≤ M)).card : ℝ) ≤
      3 * (X : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsub : S.filter (fun d => d.natAbs ≤ M) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro d hd
      obtain ⟨_, hdM⟩ := Finset.mem_filter.mp hd
      have hd_abs : |d| ≤ (M : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hdM
      exact Finset.mem_Icc.mpr (abs_le.mp hd_abs)
    have hcard := Finset.card_le_card hsub
    have hIcc : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) = 2 * (M : ℝ) + 1 := by
      rw [Int.card_Icc]
      have harg : (M : ℤ) + 1 - (-(M : ℤ)) = ((2 * M + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [harg, Int.toNat_natCast]
      push_cast; ring
    calc ((S.filter (fun d => d.natAbs ≤ M)).card : ℝ)
        ≤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) := by exact_mod_cast hcard
      _ = 2 * (M : ℝ) + 1 := hIcc
      _ ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith
  have hw_small : ∀ d ∈ S.filter (fun d => d.natAbs ≤ M),
      (bucketWeight a b X d : ℝ) ^ n ≤ (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ n := by
    intro d hd
    obtain ⟨hdS, _⟩ := Finset.mem_filter.mp hd
    have hdne : d ≠ 0 := (bucketSupport_spec a b X d hdS).1
    have hwle := hC₁ X a b d hX haX hbX hdne
    exact pow_le_pow_left₀ (by positivity) hwle n
  have hpow_small : (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ n =
      C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) n]
    rw [← Real.rpow_mul hXpos.le]
    congr 1
    ring
  have hsmall : ∑ d ∈ S.filter (fun d => d.natAbs ≤ M),
      (bucketWeight a b X d : ℝ) ^ n ≤
      3 * C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2 + 1 / 3) := by
    calc ∑ d ∈ S.filter (fun d => d.natAbs ≤ M), (bucketWeight a b X d : ℝ) ^ n
        ≤ ∑ _d ∈ S.filter (fun d => d.natAbs ≤ M),
            (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ n := Finset.sum_le_sum hw_small
      _ = ((S.filter (fun d => d.natAbs ≤ M)).card : ℝ) *
            (C₁ * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((S.filter (fun d => d.natAbs ≤ M)).card : ℝ) *
            (C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2)) := by rw [hpow_small]
      _ ≤ (3 * (X : ℝ) ^ ((1 : ℝ) / 3)) *
            (C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2)) := by
          exact mul_le_mul_of_nonneg_right hsmall_card (by positivity)
      _ = 3 * C₁ ^ n * ((X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((n : ℝ) / 2)) := by ring
      _ = 3 * C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2 + 1 / 3) := by
          rw [← Real.rpow_add hXpos]
          congr 2
          ring
  have hlarge_gt : ∀ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M),
      (X : ℝ) ^ ((1 : ℝ) / 3) < |(d : ℝ)| := by
    intro d hd
    obtain ⟨_, hdM⟩ := Finset.mem_filter.mp hd
    have hMlt' : M < d.natAbs := by omega
    have hnat : (X : ℝ) ^ ((1 : ℝ) / 3) < (d.natAbs : ℝ) :=
      lt_of_lt_of_le hMlt (by exact_mod_cast Nat.succ_le_of_lt hMlt')
    have hcast_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by
      rw [← Int.cast_abs, Nat.cast_natAbs]
    rw [hcast_abs]
    exact hnat
  have hlarge_each : ∀ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M),
      (bucketWeight a b X d : ℝ) ^ n ≤
        (K * (X : ℝ) ^ ((65 : ℝ) / 144)) ^ (n - 1) *
          (bucketWeight a b X d : ℝ) := by
    intro d hd
    obtain ⟨hdS, _⟩ := Finset.mem_filter.mp hd
    have hdne : d ≠ 0 := (bucketSupport_spec a b X d hdS).1
    have hwle := hK X a b d hX haX hbX hdne (hlarge_gt d hd)
    calc (bucketWeight a b X d : ℝ) ^ n
        = (bucketWeight a b X d : ℝ) ^ (n - 1) * (bucketWeight a b X d : ℝ) := by
          nth_rewrite 1 [show n = (n - 1) + 1 by omega]
          rw [pow_succ]
      _ ≤ (K * (X : ℝ) ^ ((65 : ℝ) / 144)) ^ (n - 1) *
            (bucketWeight a b X d : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hwle (n - 1)) (by positivity)
  have hrpow : ∀ e : ℝ, (X : ℝ) * (X : ℝ) ^ e = (X : ℝ) ^ (1 + e) := by
    intro e
    nth_rewrite 1 [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hXpos]
  have hlarge : ∑ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M),
      (bucketWeight a b X d : ℝ) ^ n ≤
      K ^ (n - 1) * (X : ℝ) ^ (1 + ((n : ℝ) - 1) * (65 / 144)) := by
    calc ∑ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M), (bucketWeight a b X d : ℝ) ^ n
        ≤ ∑ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M),
            (K * (X : ℝ) ^ ((65 : ℝ) / 144)) ^ (n - 1) *
              (bucketWeight a b X d : ℝ) := Finset.sum_le_sum hlarge_each
      _ = (K * (X : ℝ) ^ ((65 : ℝ) / 144)) ^ (n - 1) *
            ∑ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M), (bucketWeight a b X d : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (K * (X : ℝ) ^ ((65 : ℝ) / 144)) ^ (n - 1) *
            ∑ d ∈ S, (bucketWeight a b X d : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (by intro x _ _; positivity)) (by positivity)
      _ ≤ (K * (X : ℝ) ^ ((65 : ℝ) / 144)) ^ (n - 1) * (X : ℝ) := by
          gcongr
          exact_mod_cast EllipticCoverage.M4Bucket.sum_bucketWeight_le a b X
      _ = K ^ (n - 1) * ((X : ℝ) * (X : ℝ) ^ (((n : ℝ) - 1) * (65 / 144))) := by
          rw [mul_pow]
          rw [← Real.rpow_natCast ((X : ℝ) ^ ((65 : ℝ) / 144)) (n - 1)]
          rw [← Real.rpow_mul hXpos.le]
          have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          rw [hnsub]
          ring
      _ = K ^ (n - 1) * (X : ℝ) ^ (1 + ((n : ℝ) - 1) * (65 / 144)) := by
          rw [hrpow]
  have hsmall_to_target : 3 * C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2 + 1 / 3) ≤
      3 * C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) := by
    have hcoef : (0 : ℝ) ≤ 3 * C₁ ^ n := by positivity
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) hcoef
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlarge_to_target : K ^ (n - 1) * (X : ℝ) ^ (1 + ((n : ℝ) - 1) * (65 / 144)) ≤
      K ^ (n - 1) * (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) := by
    have hexp_le : 1 + ((n : ℝ) - 1) * (65 / 144) ≤ (n : ℝ) / 2 + 11 / 24 := by
      nlinarith
    have hcoef : (0 : ℝ) ≤ K ^ (n - 1) := by positivity
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 hexp_le) hcoef
  have hsum_split : ∑ d ∈ S, (bucketWeight a b X d : ℝ) ^ n =
      ∑ d ∈ S.filter (fun d => d.natAbs ≤ M), (bucketWeight a b X d : ℝ) ^ n +
      ∑ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M), (bucketWeight a b X d : ℝ) ^ n := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S)
      (p := fun d => d.natAbs ≤ M) (f := fun d => (bucketWeight a b X d : ℝ) ^ n)]
  have hconst_comb : (2 : ℝ) ^ n * (3 * C₁ ^ n + K ^ (n - 1)) ≤ C ^ (n + 1) := by
    have hCnonneg : (0 : ℝ) ≤ C := by linarith
    have h2C1 : 2 * C₁ ≤ C / 2 := by nlinarith
    have h2K : 2 * K ≤ C / 2 := by nlinarith
    have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by exact_mod_cast hn2)
    have h2n1 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by omega : 1 ≤ n - 1)
    have hconst1 : (2 : ℝ) ^ n * 3 * C₁ ^ n ≤ 3 * C ^ n / 4 := by
      calc (2 : ℝ) ^ n * 3 * C₁ ^ n = 3 * (2 * C₁) ^ n := by ring
        _ ≤ 3 * (C / 2) ^ n := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h2C1 n) (by norm_num)
        _ = 3 * C ^ n / (2 : ℝ) ^ n := by rw [div_pow]; ring
        _ ≤ 3 * C ^ n / 4 := by gcongr
    have hconst2 : (2 : ℝ) ^ n * K ^ (n - 1) ≤ C ^ (n - 1) := by
      calc (2 : ℝ) ^ n * K ^ (n - 1) = 2 * (2 * K) ^ (n - 1) := by
            nth_rewrite 1 [show n = (n - 1) + 1 by omega]
            rw [pow_succ, mul_pow]
            ring
        _ ≤ 2 * (C / 2) ^ (n - 1) := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h2K (n - 1)) (by norm_num)
        _ = 2 * C ^ (n - 1) / (2 : ℝ) ^ (n - 1) := by rw [div_pow]; ring
        _ ≤ C ^ (n - 1) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - 1))]
            simpa [mul_comm] using mul_le_mul_of_nonneg_right h2n1
              (by positivity : (0 : ℝ) ≤ C ^ (n - 1))
    have hsum1 : (2 : ℝ) ^ n * (3 * C₁ ^ n + K ^ (n - 1)) =
        (2 : ℝ) ^ n * 3 * C₁ ^ n + (2 : ℝ) ^ n * K ^ (n - 1) := by ring
    rw [hsum1]
    have hCn : C ^ (n - 1) ≤ C ^ n / 4 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left hC4 (by positivity : (0 : ℝ) ≤ C ^ (n - 1))
    have hCn1 : C ^ n ≤ C ^ (n + 1) :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ C) (Nat.le_succ n)
    have hmid : 3 * C ^ n / 4 + C ^ n / 4 = C ^ n := by ring
    linarith
  suffices hmain : (G.card : ℝ) ≤ C ^ (n + 1) * ((T.card : ℝ) + 1) *
      (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) by
    simpa only [G] using hmain
  calc (G.card : ℝ)
      = ∑ d ∈ S, ((G.filter (fun x => f x = d)).card : ℝ) := hGcard
    _ ≤ ∑ d ∈ S, (bucketWeight a b X d : ℝ) ^ n * (2 : ℝ) ^ n * (T.card : ℝ) :=
        Finset.sum_le_sum hfib
    _ = (2 : ℝ) ^ n * (T.card : ℝ) * ∑ d ∈ S, (bucketWeight a b X d : ℝ) ^ n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
    _ = (2 : ℝ) ^ n * (T.card : ℝ) *
          (∑ d ∈ S.filter (fun d => d.natAbs ≤ M), (bucketWeight a b X d : ℝ) ^ n +
           ∑ d ∈ S.filter (fun d => ¬ d.natAbs ≤ M), (bucketWeight a b X d : ℝ) ^ n) := by
        rw [hsum_split]
    _ ≤ (2 : ℝ) ^ n * (T.card : ℝ) *
          (3 * C₁ ^ n * (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) +
           K ^ (n - 1) * (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24)) := by
        gcongr
        exact hsmall.trans hsmall_to_target
        exact hlarge.trans hlarge_to_target
    _ = (2 : ℝ) ^ n * (3 * C₁ ^ n + K ^ (n - 1)) * (T.card : ℝ) *
          (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) := by ring
    _ ≤ C ^ (n + 1) * ((T.card : ℝ) + 1) *
          (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) := by
        have hT0 : (0 : ℝ) ≤ (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) :=
          Real.rpow_nonneg hXpos.le _
        have hstep1 : (2 : ℝ) ^ n * (3 * C₁ ^ n + K ^ (n - 1)) * (T.card : ℝ) ≤
            C ^ (n + 1) * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_right hconst_comb (by positivity)
        have hstep2 : C ^ (n + 1) * (T.card : ℝ) ≤
            C ^ (n + 1) * ((T.card : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (2 : ℝ) ^ n * (3 * C₁ ^ n + K ^ (n - 1)) * (T.card : ℝ) *
              (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24)
            = ((2 : ℝ) ^ n * (3 * C₁ ^ n + K ^ (n - 1)) * (T.card : ℝ)) *
              (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) := by ring
          _ ≤ (C ^ (n + 1) * (T.card : ℝ)) *
              (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) :=
              mul_le_mul_of_nonneg_right hstep1 hT0
          _ ≤ (C ^ (n + 1) * ((T.card : ℝ) + 1)) *
              (X : ℝ) ^ ((n : ℝ) / 2 + 11 / 24) :=
              mul_le_mul_of_nonneg_right hstep2 hT0


end EllipticCoverage.M4Char0
