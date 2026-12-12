-- SPDX-License-Identifier: Apache-2.0
module

public import T4.ConjugateLifts
public import T4.PadicRootBound
public import EllipticCoverage.M4Semaev.SemaevBiconditional

@[expose] public section

/-! ## SnSlice -/
section
/-!
One-variable specialization of the Semaev polynomial.
The first slot is free, and the remaining abscissas are integers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Slices

open EllipticCoverage M1SemaevSn M1SemaevEval M1TwoTorsionSemaev
open T4.Separation T4.Signs
open Polynomial

variable {n : ℕ}

noncomputable def snSlice (A B : ℤ) (x : Fin n → ℤ) : Polynomial ℤ :=
  MvPolynomial.eval₂ C
    (pointEval (n+1) (Fin.cons X (fun i => C (x i))) (C A) (C B)) (Sn (n+1))

private theorem map_pointEval {R S : Type*} {m : ℕ} (f : R → S) (x : Fin m → R) (a b : R) :
    f ∘ pointEval m x a b = pointEval m (f ∘ x) (f a) (f b) := by
  funext i
  simp only [Function.comp_apply, pointEval]
  split_ifs <;> rfl

/-- Polynomial evaluation commutes with the specialization over any commutative target. -/
theorem eval₂_snSlice {S : Type*} [CommSemiring S] (f : ℤ →+* S)
    (A B : ℤ) (x : Fin n → ℤ) (b : S) :
    (snSlice A B x).eval₂ f b =
      MvPolynomial.eval₂ f (pointEval (n+1) (Fin.cons b (fun i => f (x i))) (f A) (f B))
        (Sn (n+1)) := by
  rw [snSlice, ← coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, eval₂RingHom_comp_C,
    map_pointEval]
  have ht :
      (eval₂RingHom f b) ∘ (Fin.cons (X : Polynomial ℤ) (fun i => C (x i)) :
        Fin (n+1) → Polynomial ℤ) = (Fin.cons b (fun i => f (x i)) : Fin (n+1) → S) := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, Fin.cons_zero, coe_eval₂RingHom, eval₂_X]
    | succ i => simp only [Function.comp_apply, Fin.cons_succ, coe_eval₂RingHom, eval₂_C]
  rw [ht]
  simp only [coe_eval₂RingHom, eval₂_C]

theorem eval_snSlice (A B : ℤ) (x : Fin n → ℤ) (x₀ : ℤ) :
    (snSlice A B x).eval x₀ =
      MvPolynomial.eval (pointEval (n+1) (Fin.cons x₀ x) A B) (Sn (n+1)) :=
  eval₂_snSlice (RingHom.id ℤ) A B x x₀

/-- Congruent tail abscissas preserve the specialized value modulo any natural modulus. -/
theorem eval_snSlice_modEq (A B x₀ : ℤ) {x' x : Fin n → ℤ} {m : ℕ}
    (h : ∀ i, x' i ≡ x i [ZMOD (m : ℤ)]) :
    (snSlice A B x').eval x₀ ≡ (snSlice A B x).eval x₀ [ZMOD (m : ℤ)] := by
  let f := Int.castRingHom (ZMod m)
  have ht : (fun i => f (x' i)) = (fun i => f (x i)) :=
    funext fun i => (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h i)
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  change f ((snSlice A B x').eval x₀) = f ((snSlice A B x).eval x₀)
  rw [← eval₂_at_apply, ← eval₂_at_apply, eval₂_snSlice, eval₂_snSlice, ht]

theorem eval_snSlice_modEq_pow (A B x₀ : ℤ) {x' x : Fin n → ℤ} {p k : ℕ}
    (h : ∀ i, x' i ≡ x i [ZMOD (p : ℤ)^k]) :
    (snSlice A B x').eval x₀ ≡ (snSlice A B x).eval x₀ [ZMOD (p : ℤ)^k] := by
  rw [← Nat.cast_pow]
  apply eval_snSlice_modEq
  simpa only [Nat.cast_pow] using h

variable {K : Type*} [Field K] [DecidableEq K] {A B : ℤ} {x : Fin n → ℤ}
    {P : Fin n → (shortWeierstrass (A : K) (B : K)).Point} {b : K}

/-- A finite sum supplies a root by completing the zero-sum tuple with its negative. -/
theorem snSlice_root (hn : 3 ≤ n+1)
    (hP : ∀ i, xOpt (P i) = some (x i : K)) (hb : xOpt (∑ i, P i) = some b) :
    (snSlice A B x).eval₂ (Int.castRingHom K) b = 0 := by
  let W := shortWeierstrass (A : K) (B : K)
  let u : Fin (n+1) → K := Fin.cons b (fun i => (x i : K))
  let T : Fin (n+1) → W.Point := Fin.cons (-(∑ i, P i)) P
  have hu : ∀ i, xOpt (T i) = some (u i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [T, u, Fin.cons_zero]
      exact ((xOpt_eq_iff _ _).mpr (Or.inr rfl)).trans hb
    | succ i => simpa only [T, u, Fin.cons_succ] using hP i
  have hcoords : ∀ i, ∃ y, ∃ h : W.Nonsingular (u i) y, T i = .some _ _ h :=
    fun i => xOpt_eq_some_iff.mp (hu i)
  choose y hns hy using hcoords
  have hs : (∑ i, T i) = 0 := by simp only [T, Fin.sum_cons, neg_add_cancel]
  rw [eval₂_snSlice]
  refine M4Semaev.Sn_eq_zero_of_sum_zero_uncond (n+1) hn (A : K) (B : K) u y hns ?_
  exact (Finset.sum_congr rfl (fun i _ => (hy i).symm)).trans hs

theorem snSlice_signed_root (hn : 3 ≤ n+1) (hP : ∀ i, xOpt (P i) = some (x i : K))
    (s : Fin n → Bool) (hb : xOpt (signedSum P s) = some b) :
    (snSlice A B x).eval₂ (Int.castRingHom K) b = 0 := by
  refine snSlice_root (P := signed P s) hn ?_ hb
  intro i
  apply Eq.trans _ (hP i)
  apply (xOpt_eq_iff _ _).mpr
  cases hi : s i <;> simp [signed, hi]

theorem snSlice_root_xCoord (hn : 3 ≤ n+1) (hP : ∀ i, P i ≠ 0)
    (hx : ∀ i, (P i).xCoord = (x i : K)) (hs : (∑ i, P i) ≠ 0) :
    (snSlice A B x).eval₂ (Int.castRingHom K) (∑ i, P i).xCoord = 0 := by
  have hcoord (T : (shortWeierstrass (A : K) (B : K)).Point) (h : T ≠ 0) :
      xOpt T = some T.xCoord := by
    cases T with
    | zero => exact False.elim (h rfl)
    | some _ _ _ => rw [WeierstrassCurve.Affine.Point.xCoord_some]; rfl
  exact snSlice_root (P := P) hn (fun i => (hcoord (P i) (hP i)).trans
    (congrArg Option.some (hx i))) (hcoord _ hs)

end T4.Slices
end

/-! ## EllipticV2 -/
section
/-!
A valuation inequality for all ordered affine zero sums at fixed abscissas.
The first abscissa is the free variable of the univariate polynomial.
All remaining abscissas may be perturbed before applying the root bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace T4.Geometric
open EllipticCoverage T4.Separation T4.Signs T4.Slices T4.Weighted T4.Lift

theorem valuation_bound_at {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    (hg : M4Core.IsGoodPrime A B p) {n : ℕ} (hn : 3 ≤ (n+1)+1)
    (x : Fin ((n+1)+1) → ℤ) (Q : Fin ((n+1)+1) → (ModCurve p A B).Point)
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (N : ℤ) (hN : N ≠ 0)
    (heval : (snSlice A B (fun i : Fin (n+1) => x i.succ)).eval (x 0) = N) :
    (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs := by
  classical
  obtain ⟨G,instG,ρ,j,hj,hr⟩ := Reduction.exists_reduction hg
  let _ : AddCommGroup G := instG
  let Qt := fun i : Fin (n+1) => Q i.succ
  let xt := fun i : Fin (n+1) => x i.succ
  have hQt : ∀ i, xOpt (Qt i) = some (xt i : ZMod p) := fun i => hQ i.succ
  have hred : Reduces (A := A) (B := B) (p := p) ρ j := hr
  obtain ⟨P,y,hy,hP,hrP,hi⟩ := choose_lifts hg hred Qt xt hQt (padicValNat p N.natAbs)
  let r := fun s : Fin (n+1) → Bool => (signedSum P s).xCoord
  have hop (s : Fin (n+1) → Bool) : xOpt (signedSum P s) = some (r s) :=
    xOpt_some.mpr ⟨signedSum_ne_zero hi s, rfl⟩
  have hc := eval_snSlice_modEq_pow A B (x 0) hy
  change (snSlice A B xt).eval (x 0) = N at heval
  rw [heval] at hc
  refine PadicBound.root_bound (p := p) (reps Qt (Q 0) 0) r (snSlice A B y)
    (x 0) N (z Qt) (zeroLifts A B p x).card hN hc ?_ ?_ ?_ ?_ (sign_count_zeroLifts hQ 0)
  · intro s hs t ht hst
    exact signedSum_xOpt_injOn hi (show s 0 = true from (mem_reps.mp hs).1)
      (show t 0 = true from (mem_reps.mp ht).1) ((hop s).trans ((congrArg Option.some hst).trans (hop t).symm))
  · intro s _
    exact snSlice_signed_root hn hP s (hop s)
  · intro s hs
    exact close_at_label hred (hQ 0) hrP hi hs
  · intro s hs
    exact bound_at_label hred hj (hQ 0) hQt hP hrP hi hs

/-- No extra geometric or analytic hypothesis. -/
theorem semaev_V2 (A B : ℤ) : V2 A B := by
  classical
  intro p hp hg m hm x N hN
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      by_cases he : (zeroLifts A B p x).Nonempty
      · obtain ⟨Q,hQ⟩ := he
        refine valuation_bound_at hg hm x Q (mem_zeroLifts_iff.mp hQ).2 N hN ?_
        rw [eval_snSlice]
        have hx : (Fin.cons (x 0) (fun i : Fin (n+1) => x i.succ) :
            Fin ((n+1)+1) → ℤ) = x := by
          funext i
          cases i using Fin.cases <;> simp
        rw [hx]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
        exact Nat.zero_le _

end T4.Geometric
end
