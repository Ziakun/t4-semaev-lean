-- SPDX-License-Identifier: Apache-2.0
module

public import T4.Reduction

@[expose] public section

/-! ## LiftChoice -/
section
/-!
Choose integer perturbations in an arbitrarily deep congruence class.
There is no requirement that an ordinate be nonzero in the residue field.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace T4.Lift
open EllipticCoverage M1TwoTorsionSemaev
open T4.Separation WeierstrassCurve.Affine
open scoped Classical
variable {A B : ℤ} {p : ℕ} [hp : Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type} [AddCommGroup G]

noncomputable abbrev Curve (p : ℕ) [Fact p.Prime] (A B : ℤ) :=
  shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)

abbrev ModCurve (p : ℕ) (A B : ℤ) := M4Core.shortWeierstrassMod p A B

def Reduces (ρ : (Curve p A B).Point →+ G) (j : (ModCurve p A B).Point →+ G) : Prop :=
  ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
    ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
    (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
      ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1)

variable {ρ : (Curve p A B).Point →+ G} {j : (ModCurve p A B).Point →+ G}

theorem xOpt_some {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {P : W.Point} {x : K} :
    xOpt P = some x ↔ P ≠ 0 ∧ P.xCoord = x := by
  cases P with
  | zero => simp [xOpt, ← Point.zero_def]
  | some a b h => simp [xOpt, Point.some_ne_zero]

theorem choose_one (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    (Q : (ModCurve p A B).Point) (x y : ℤ) (hQ : xOpt Q = some (x : ZMod p))
    (hy : (p : ℤ) ∣ y - x) :
    ∃ P : (Curve p A B).Point, xOpt P = some (y : PadicAlgCl p) ∧ ρ P = j Q := by
  obtain ⟨P, hP, hx, hop⟩ := Reduction.exists_affine_point hg (y : PadicAlgCl p)
  obtain ⟨hQ0,hQx⟩ := xOpt_some.mp hQ
  have hs : ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 := by
    rw [hx, ← Int.cast_sub, ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', Padic.norm_intCast_lt_one_iff]
    exact hy
  rcases (hr P Q hP hQ0 x hQx).1.mpr hs with h | h
  · exact ⟨P, hop, h⟩
  · exact ⟨-P, xOpt_some.mpr ⟨neg_ne_zero.mpr hP, by rw [Point.xCoord_neg, hx]⟩,
      by rw [map_neg, h, neg_neg]⟩

theorem infinite_choices (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    (Q : (ModCurve p A B).Point) (x : ℤ) (hQ : xOpt Q = some (x : ZMod p))
    (k : ℕ) :
    {P : (Curve p A B).Point | ∃ y : ℤ, y ≡ x [ZMOD (p : ℤ) ^ (k+1)] ∧
      xOpt P = some (y : PadicAlgCl p) ∧ ρ P = j Q}.Infinite := by
  let f : ℤ → ℤ := fun t => x + (p : ℤ) ^ (k+1) * t
  have h (t : ℤ) : (p : ℤ) ^ (k+1) ∣ f t - x :=
    ⟨t, by simp [f]⟩
  choose P hP hrP using fun t : ℤ =>
    choose_one hg hr Q x (f t) hQ ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans (h t))
  have hinj : Function.Injective P := by
    intro s t hst
    have he : (f s : PadicAlgCl p) = (f t : PadicAlgCl p) :=
      Option.some.inj (by rw [← hP s, ← hP t, hst])
    have he' : f s = f t := Int.cast_injective he
    have hne : (p : ℤ) ^ (k+1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    exact mul_left_cancel₀ hne (add_left_cancel he')
  exact Set.infinite_of_injective_forall_mem hinj fun t =>
    ⟨f t, (Int.modEq_iff_dvd.mpr (h t)).symm, hP t, hrP t⟩

theorem choose_lifts (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    {n : ℕ} (Q : Fin n → (ModCurve p A B).Point) (x : Fin n → ℤ)
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (k : ℕ) :
    ∃ (P : Fin n → (Curve p A B).Point) (y : Fin n → ℤ),
      (∀ i, y i ≡ x i [ZMOD (p : ℤ) ^ (k+1)]) ∧
      (∀ i, xOpt (P i) = some (y i : PadicAlgCl p)) ∧
      (∀ i, ρ (P i) = j (Q i)) ∧ Function.Injective (signedSum P) := by
  obtain ⟨P,hP,hi⟩ := exists_separated_points _
    (fun i => infinite_choices hg hr (Q i) (x i) (hQ i) k)
  simp only [Set.mem_ofPred_eq] at hP
  choose y hy hx hr' using hP
  exact ⟨P,y,hy,hx,hr',hi⟩

end T4.Lift
end
