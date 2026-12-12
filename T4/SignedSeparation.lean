-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M1TwoTorsionSemaev.TwoTorsionChord
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Abel

@[expose] public section

/-! ## SignedSeparation -/
section
/-! Finite avoidance for independent choices of signed sums.

All labels are kept, including signs on points reducing to two-torsion.
The avoidance and injectivity arguments take place before reduction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Separation

section Group

variable {E : Type*} [AddCommGroup E] {n : ℕ}

def signedSum (P : Fin n → E) (s : Fin n → Bool) : E :=
  ∑ i, if s i then P i else -P i

theorem finite_double_fibre (h2 : {P : E | P + P = 0}.Finite) (a : E) :
    {P : E | P + P = a}.Finite := by
  by_cases h : ∃ Q : E, Q + Q = a
  · obtain ⟨Q, hQ⟩ := h
    apply (h2.image (fun P => P + Q)).subset
    intro P hP
    refine ⟨P - Q, ?_, sub_add_cancel P Q⟩
    change P + P = a at hP
    change P - Q + (P - Q) = 0
    rw [show P - Q + (P - Q) = P + P - (Q + Q) by abel, hP, hQ, sub_self]
  · exact Set.finite_empty.subset fun P hP => False.elim (h ⟨P, hP⟩)

theorem signedSum_cons (x : E) (P : Fin n → E) (s : Fin (n+1) → Bool) :
    signedSum (Fin.cons x P) s =
      (if s 0 then x else -x) + signedSum P (fun i => s i.succ) := by
  simp only [signedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The possible first points causing an intersection of the two translates
    of the already constructed finite set lie in finitely many fibres of doubling. -/
theorem choose_separating_point (h2 : {P : E | P + P = 0}.Finite)
    (A : Set E) (hA : A.Infinite) (P : Fin n → E) :
    ∃ x ∈ A, ∀ s t : Fin n → Bool, x + signedSum P s ≠ -x + signedSum P t := by
  let bad := ⋃ s : Fin n → Bool, ⋃ t : Fin n → Bool,
    {x : E | x + x = signedSum P t - signedSum P s}
  have hbad : bad.Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => finite_double_fibre h2 _
  obtain ⟨x, hx, hx'⟩ := (hA.sdiff hbad).nonempty
  refine ⟨x, hx, ?_⟩
  intro s t h
  apply hx'
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨t, ?_⟩⟩
  change x + x = signedSum P t - signedSum P s
  calc
    x + x = x + (x + signedSum P s) - signedSum P s := by abel
    _ = signedSum P t - signedSum P s := by rw [h]; abel

/-- Infinite choice sets may be different, overlap or coincide. -/
theorem exists_separated (h2 : {P : E | P + P = 0}.Finite)
    (A : Fin n → Set E) (hA : ∀ i, (A i).Infinite) :
    ∃ P : Fin n → E, (∀ i, P i ∈ A i) ∧ Function.Injective (signedSum P) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨P, hP, hi⟩ := ih (fun i => A i.succ) (fun i => hA i.succ)
    obtain ⟨x, hx, hsep⟩ := choose_separating_point h2 (A 0) (hA 0) P
    refine ⟨Fin.cons x P, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hx
      | succ i => simpa only [Fin.cons_succ] using hP i
    intro s t h
    rw [signedSum_cons, signedSum_cons] at h
    have hz : s 0 = t 0 := by
      cases hs : s 0 <;> cases ht : t 0
      · rfl
      · exact False.elim (hsep (fun i => t i.succ) (fun i => s i.succ)
          (by simpa [hs, ht] using h.symm))
      · exact False.elim (hsep (fun i => s i.succ) (fun i => t i.succ)
          (by simpa [hs, ht] using h))
      · rfl
    rw [hz] at h
    have htail := hi (add_left_cancel h)
    funext i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact congrFun htail i

theorem signedSum_flip (P : Fin n → E) (s : Fin n → Bool) :
    signedSum P (fun i => !(s i)) = -signedSum P s := by
  unfold signedSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases hs : s i <;> simp [hs]

theorem signedSum_ne_zero {P : Fin (n+1) → E} (hP : Function.Injective (signedSum P))
    (s : Fin (n+1) → Bool) : signedSum P s ≠ 0 := by
  intro h
  have hf : signedSum P (fun i => !(s i)) = signedSum P s := by
    rw [signedSum_flip, h, neg_zero]
  have hz := congrFun (hP hf) 0
  change (!(s 0)) = s 0 at hz
  cases hs : s 0 <;> simp [hs] at hz

theorem eq_of_eq_or_neg {P : Fin (n+1) → E} (hP : Function.Injective (signedSum P))
    {s t : Fin (n+1) → Bool} (hs : s 0 = true) (ht : t 0 = true)
    (h : signedSum P s = signedSum P t ∨ signedSum P s = -signedSum P t) : s = t := by
  rcases h with h | h
  · exact hP h
  rw [← signedSum_flip] at h
  have hz := congrFun (hP h) 0
  simp [hs, ht] at hz

end Group

section Curve

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

/-- The missing coordinate of the neutral point is distinguished from the field element 0. -/
def xOpt : W.Point → Option F
  | .zero => none
  | .some x _ _ => some x

theorem xOpt_eq_iff (P Q : W.Point) : xOpt P = xOpt Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => cases Q <;> simp [xOpt, WeierstrassCurve.Affine.Point.neg_def,
      WeierstrassCurve.Affine.Point.neg]
  | some x y h =>
    cases Q with
    | zero => simp [xOpt, WeierstrassCurve.Affine.Point.neg_def,
        WeierstrassCurve.Affine.Point.neg]
    | some u v k =>
      rw [xOpt, xOpt, Option.some.injEq]
      exact WeierstrassCurve.Affine.Point.X_eq_iff

variable [DecidableEq F]

/-- Finite two-torsion for the full nonsingular affine group of a Weierstrass curve. -/
theorem finite_two_torsion [NeZero (2 : F)] (W : WeierstrassCurve.Affine F) :
    {P : W.Point | P + P = 0}.Finite := by
  have hpoly : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro h
    have hc := Cubic.coeff_eq_a (P := W.twoTorsionPolynomial)
    rw [h, Polynomial.coeff_zero] at hc
    change (0 : F) = 4 at hc
    exact (mul_ne_zero (NeZero.ne (2 : F)) (NeZero.ne (2 : F)))
      (by rw [show (2 : F) * 2 = 4 by norm_num, ← hc])
  have hfin := ((Polynomial.finite_setOfPred_isRoot hpoly).image Option.some).insert none
  refine Set.Finite.of_injOn (f := xOpt) ?_ ?_ hfin
  · intro P hP
    cases P with
    | zero => exact Set.mem_insert _ _
    | some x y h =>
      exact Set.mem_insert_of_mem _ ⟨x,
        WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h hP, rfl⟩
  · intro P _ Q hQ hx
    change Q + Q = 0 at hQ
    exact ((xOpt_eq_iff P Q).mp hx).elim id
      fun h => h.trans (eq_neg_of_add_eq_zero_left hQ).symm

theorem exists_separated_points [NeZero (2 : F)] {n : ℕ}
    (A : Fin n → Set W.Point) (hA : ∀ i, (A i).Infinite) :
    ∃ P : Fin n → W.Point, (∀ i, P i ∈ A i) ∧ Function.Injective (signedSum P) :=
  exists_separated (finite_two_torsion W) A hA

theorem signedSum_xOpt_injOn {n : ℕ} {P : Fin (n+1) → W.Point}
    (hP : Function.Injective (signedSum P)) :
    Set.InjOn (fun s => xOpt (signedSum P s)) {s : Fin (n+1) → Bool | s 0 = true} := by
  intro s hs t ht h
  exact eq_of_eq_or_neg hP hs ht ((xOpt_eq_iff _ _).mp h)

end Curve

end T4.Separation
end
