-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Tactic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section
/-!
# Hensel lifting and the generalized monomial determinant divisibility (G1)

Given a curve `F(x,w) = x^3 - d w^2 + a x + b`, points `(x,w)` and `(x0,w0)`
whose coordinates agree modulo `p`, and the nondegeneracy condition
`p ∤ 2 d w0`, we construct a polynomial `σ_m` (via `henselSigma`) such that

  `w - (w0 + σ_m(x - x0)) ≡ 0  (mod p^m)`.

The construction is the Newton/Hensel recursion
`σ_{m+1} = e_{m+1} · (R(T) - d σ_m(T)^2)` with `(2 d w0) e_{m+1} ≡ 1 (mod p^{m+1})`.

As an application, for any `k` points in one residue class, the determinant of
an arbitrary polynomial-evaluation matrix built from `k` polynomials is
divisible by `p ^ (k (k - 1) / 2)`.  Specialising the polynomials to the
reduced basis `{x^r, x^r w}` yields the divisibility needed by the planar
coverage argument.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace EllipticCoverage.M2PlanarDetClose

lemma orderEmb_fin_ge_aux : ∀ (n : ℕ) (e : Fin n ↪o ℕ) (i : Fin n), (i : ℕ) ≤ e i
  | 0, e, i => i.elim0
  | n + 1, e, i => by
      cases i using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ j =>
          let e' : Fin n ↪o ℕ :=
            OrderEmbedding.ofStrictMono (fun k => e (Fin.castSucc k))
              (fun a b hab => e.strictMono (by simpa using hab))
          have ih := orderEmb_fin_ge_aux n e' j
          have hlt : e (Fin.castSucc j) < e j.succ :=
            e.strictMono (Fin.castSucc_lt_succ (i := j))
          have hcoe : e' j = e (Fin.castSucc j) := rfl
          rw [hcoe] at ih
          have : (j : ℕ) + 1 ≤ e j.succ := by omega
          simpa [Fin.val_succ] using this

lemma orderEmb_fin_ge (k : ℕ) (e : Fin k ↪o ℕ) (i : Fin k) : (i : ℕ) ≤ e i :=
  orderEmb_fin_ge_aux k e i

lemma sum_injective_ge (k : ℕ) (r : Fin k → ℕ) (hr : Function.Injective r) :
    k * (k - 1) / 2 ≤ ∑ i, r i := by
  classical
  let S : Finset ℕ := Finset.univ.image r
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i, r i = ∑ x ∈ S, x := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact hr hxy
  have hmap : S = Finset.univ.map (S.orderEmbOfFin hcard).toEmbedding :=
    (Finset.map_orderEmbOfFin_univ S hcard).symm
  have hsum2 : ∑ x ∈ S, x = ∑ i : Fin k, (S.orderEmbOfFin hcard i : ℕ) := by
    conv_lhs => rw [hmap]
    rw [Finset.sum_map]
    simp
  rw [hsum, hsum2]
  calc k * (k - 1) / 2 = ∑ i : Fin k, (i : ℕ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i) k, Finset.sum_range_id]
    _ ≤ ∑ i : Fin k, (S.orderEmbOfFin hcard i : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        exact orderEmb_fin_ge k (S.orderEmbOfFin hcard) i

lemma sum_injective_ge_card {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (hr : Function.Injective r) :
    Fintype.card ι * (Fintype.card ι - 1) / 2 ≤ ∑ i, r i := by
  classical
  let e := Fintype.equivFin ι
  have hr' : Function.Injective (fun i : Fin (Fintype.card ι) => r (e.symm i)) := by
    intro a b hab
    exact e.symm.injective (hr hab)
  calc Fintype.card ι * (Fintype.card ι - 1) / 2
      ≤ ∑ i : Fin (Fintype.card ι), r (e.symm i) :=
        sum_injective_ge _ _ hr'
    _ = ∑ i : ι, r i := e.symm.sum_comp r

noncomputable section

lemma det_poly_eval_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℤ) (t : ι → ℤ) (φ : ι → ℤ[X]) (ht : ∀ i, p ∣ t i) :
    p ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) ∣
      (Matrix.of (fun i j => (φ j).eval (t i))).det := by
  classical
  let R : ℕ := Finset.univ.sup (fun j : ι => (φ j).natDegree)
  let R1 : ℕ := R + 1
  have hdeg : ∀ j : ι, (φ j).natDegree < R1 := by
    intro j
    have hle : (φ j).natDegree ≤ R :=
      Finset.le_sup (f := fun j : ι => (φ j).natDegree) (Finset.mem_univ j)
    dsimp [R1]; omega
  have heval : ∀ (j : ι) (x : ℤ),
      (φ j).eval x = ∑ r : Fin R1, (φ j).coeff (r : ℕ) * x ^ (r : ℕ) := by
    intro j x
    rw [Polynomial.eval_eq_sum_range' (hdeg j) x]
    rw [← Fin.sum_univ_eq_sum_range (fun r => (φ j).coeff r * x ^ r) R1]
  let A : Matrix ι ι ℤ := fun i j => (φ j).eval (t i)
  let c : ι → Fin R1 → ℤ := fun j r => (φ j).coeff (r : ℕ)
  let B : (ι → Fin R1) → Matrix ι ι ℤ :=
    fun r => Matrix.of (fun a b => t a ^ ((r b) : ℕ))
  have hdet : A.det = ∑ r : ι → Fin R1, (∏ i, c i (r i)) * (B r).det := by
    calc A.det
        = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) *
            ∏ i, (∑ r : Fin R1, c i r * t (σ i) ^ (r : ℕ)) := by
          rw [Matrix.det_apply']
          apply Finset.sum_congr rfl
          intro σ _
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          exact heval i (t (σ i))
      _ = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) *
            ∑ r : ι → Fin R1, ∏ i, (c i (r i) * t (σ i) ^ ((r i) : ℕ)) := by
          apply Finset.sum_congr rfl
          intro σ _
          congr 1
          rw [Fintype.prod_sum]
      _ = ∑ σ : Equiv.Perm ι, ∑ r : ι → Fin R1,
            (Equiv.Perm.sign σ : ℤ) * ∏ i, (c i (r i) * t (σ i) ^ ((r i) : ℕ)) := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.mul_sum]
      _ = ∑ r : ι → Fin R1, ∑ σ : Equiv.Perm ι,
            (Equiv.Perm.sign σ : ℤ) * ∏ i, (c i (r i) * t (σ i) ^ ((r i) : ℕ)) := by
          rw [Finset.sum_comm]
      _ = ∑ r : ι → Fin R1, (∏ i, c i (r i)) *
            ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i, t (σ i) ^ ((r i) : ℕ) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.prod_mul_distrib]
          ring
      _ = ∑ r : ι → Fin R1, (∏ i, c i (r i)) * (B r).det := by
          apply Finset.sum_congr rfl
          intro r _
          congr 1
          rw [Matrix.det_apply']
          rfl
  change p ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) ∣ A.det
  rw [hdet]
  apply Finset.dvd_sum
  intro r _
  by_cases hr : Function.Injective r
  · have hu : ∀ i : ι, ∃ u : ℤ, t i = p * u := ht
    choose u hu using hu
    let W : Matrix ι ι ℤ := fun a b => u a ^ ((r b) : ℕ)
    have hB : B r = W * Matrix.diagonal (fun b : ι => p ^ ((r b) : ℕ)) := by
      ext a b
      rw [Matrix.mul_diagonal]
      simp only [B, W, Matrix.of_apply, hu a, mul_pow]
      ring
    have hdetB : (B r).det = W.det * p ^ (∑ b : ι, ((r b) : ℕ)) := by
      rw [hB, Matrix.det_mul, Matrix.det_diagonal]
      congr 1
      rw [Finset.prod_pow_eq_pow_sum]
    have hr' : Function.Injective (fun b : ι => ((r b : ℕ))) :=
      fun a b hab => hr (Fin.ext hab)
    have hsumge : Fintype.card ι * (Fintype.card ι - 1) / 2 ≤ ∑ b : ι, ((r b) : ℕ) :=
      sum_injective_ge_card (fun b => (r b : ℕ)) hr'
    have hdvd : p ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) ∣ (B r).det := by
      rw [hdetB]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hsumge) _
    exact dvd_mul_of_dvd_right hdvd _
  · have hni : ¬ Function.Injective r := hr
    rw [Function.Injective] at hni
    push Not at hni
    obtain ⟨a, b, hrab, hne⟩ := hni
    have hzero : (B r).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro row
      simp only [B, Matrix.of_apply]
      rw [hrab]
    rw [hzero, mul_zero]
    exact dvd_zero _

lemma exists_inv_mod_pow (p : ℕ) (hp : p.Prime) (D0 : ℤ) (hD0 : ¬ (p:ℤ) ∣ D0) (m : ℕ) :
    ∃ e : ℤ, D0 * e ≡ 1 [ZMOD (p:ℤ)^m] := by
  have hpn : ¬ p ∣ D0.natAbs := by
    intro h
    apply hD0
    exact Int.natCast_dvd.mpr h
  have hcop : Nat.Coprime D0.natAbs (p^m) := Nat.Prime.coprime_pow_of_not_dvd hp hpn
  obtain ⟨y, hy⟩ := Int.mod_coprime hcop
  have hcast : (((p^m : ℕ) : ℤ)) = (p:ℤ)^m := by push_cast; ring
  rw [hcast] at hy
  refine ⟨if 0 ≤ D0 then y else -y, ?_⟩
  split_ifs with h
  · rwa [Int.natAbs_of_nonneg h] at hy
  · have hneg : D0 = - (D0.natAbs : ℤ) := by
      have hle : D0 ≤ 0 := le_of_lt (lt_of_not_ge h)
      have hnat : ((D0.natAbs : ℕ) : ℤ) = -D0 := Int.ofNat_natAbs_of_nonpos hle
      linarith
    rw [hneg]
    simpa using hy

lemma int_gcd_pow_prime_eq_one (p : ℕ) (hp : p.Prime) (D0 : ℤ)
    (hD0 : ¬ (p:ℤ) ∣ D0) (m : ℕ) : Int.gcd D0 ((p:ℤ)^m) = 1 := by
  obtain ⟨e, he⟩ := exists_inv_mod_pow p hp D0 hD0 m
  rw [Int.modEq_iff_dvd] at he
  obtain ⟨q, hq⟩ := he
  have hbez : (1:ℤ) = D0 * e + ((p:ℤ)^m) * q := by linarith
  apply Nat.dvd_one.mp
  rw [Int.gcd_dvd_iff]
  exact ⟨e, q, hbez⟩

def Rpoly (d a b x0 w0 : ℤ) : ℤ[X] :=
  C (x0^3 - d*w0^2 + a*x0 + b) + C (3*x0^2 + a) * X + C (3*x0) * X^2 + X^3

def henselSigma (d a b x0 w0 : ℤ) (e : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | m+1 => C (e (m+1)) * (Rpoly d a b x0 w0 - C d * (henselSigma d a b x0 w0 e m)^2)

lemma eval_Rpoly (d a b x0 w0 t : ℤ) :
    (Rpoly d a b x0 w0).eval t =
      (x0^3 - d*w0^2 + a*x0 + b) + (3*x0^2 + a)*t + (3*x0)*t^2 + t^3 := by
  simp [Rpoly]

lemma eval_henselSigma_succ (d a b x0 w0 : ℤ) (e : ℕ → ℤ) (m : ℕ) (t : ℤ) :
    (henselSigma d a b x0 w0 e (m+1)).eval t =
      e (m+1) * ((Rpoly d a b x0 w0).eval t - d * ((henselSigma d a b x0 w0 e m).eval t)^2) := by
  simp [henselSigma]

lemma eval_henselSigma_zero (d a b x0 w0 : ℤ) (e : ℕ → ℤ) (t : ℤ) :
    (henselSigma d a b x0 w0 e 0).eval t = 0 := by simp [henselSigma]

lemma F0_dvd_of_same_class (p : ℕ) (d a b x0 w0 x w : ℤ)
    (hcurve : x^3 - d*w^2 + a*x + b = 0)
    (hx : (p:ℤ) ∣ x - x0) (hw : (p:ℤ) ∣ w - w0) :
    (p:ℤ) ∣ x0^3 - d*w0^2 + a*x0 + b := by
  have hxmod : x ≡ x0 [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa only [neg_sub] using (dvd_neg.mpr hx)
  have hwmod : w ≡ w0 [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa only [neg_sub] using (dvd_neg.mpr hw)
  have hxZ : (x : ZMod p) = (x0 : ZMod p) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hxmod
  have hwZ : (w : ZMod p) = (w0 : ZMod p) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hwmod
  have hxZ' : (x0 : ZMod p) = (x : ZMod p) := hxZ.symm
  have hwZ' : (w0 : ZMod p) = (w : ZMod p) := hwZ.symm
  have hzero : ((x0^3 - d*w0^2 + a*x0 + b : ℤ) : ZMod p) = 0 := by
    calc ((x0^3 - d*w0^2 + a*x0 + b : ℤ) : ZMod p)
        = ((x^3 - d*w^2 + a*x + b : ℤ) : ZMod p) := by
            push_cast
            rw [hxZ', hwZ']
      _ = 0 := by rw [hcurve]; simp
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero

lemma henselSigma_eval_dvd_p (p : ℕ) (d a b x0 w0 : ℤ) (e : ℕ → ℤ)
    (x w : ℤ) (hcurve : x^3 - d*w^2 + a*x + b = 0)
    (hx : (p:ℤ) ∣ x - x0) (hw : (p:ℤ) ∣ w - w0) :
    ∀ m, (p:ℤ) ∣ (henselSigma d a b x0 w0 e m).eval (x - x0) := by
  intro m
  induction m with
  | zero => simp [henselSigma]
  | succ m ih =>
      rw [eval_henselSigma_succ]
      rw [eval_Rpoly]
      have hR : (p:ℤ) ∣ (x0^3 - d*w0^2 + a*x0 + b) + (3*x0^2 + a)*(x-x0) + (3*x0)*(x-x0)^2 + (x-x0)^3 := by
        have h1 : (p:ℤ) ∣ (3*x0^2 + a)*(x-x0) := dvd_mul_of_dvd_right hx _
        have hxsq : (p:ℤ) ∣ (x-x0)^2 := by
          rw [pow_two]; exact dvd_mul_of_dvd_left hx _
        have h2 : (p:ℤ) ∣ (3*x0)*(x-x0)^2 := dvd_mul_of_dvd_right hxsq (3*x0)
        have h3 : (p:ℤ) ∣ (x-x0)^3 := by
          rw [pow_succ]; exact dvd_mul_of_dvd_left hxsq _
        have h0 : (p:ℤ) ∣ x0^3 - d*w0^2 + a*x0 + b := F0_dvd_of_same_class p d a b x0 w0 x w hcurve hx hw
        exact dvd_add (dvd_add (dvd_add h0 h1) h2) h3
      have hsq : (p:ℤ) ∣ d * ((henselSigma d a b x0 w0 e m).eval (x - x0))^2 := by
        have hs : (p:ℤ) ∣ ((henselSigma d a b x0 w0 e m).eval (x - x0))^2 := by
          rw [pow_two]; exact dvd_mul_of_dvd_left ih _
        exact dvd_mul_of_dvd_right hs d
      exact dvd_mul_of_dvd_right (dvd_sub hR hsq) _

lemma hensel_sigma_spec (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ)
    (hD0 : ¬ (p:ℤ) ∣ (2*d*w0)) (e : ℕ → ℤ)
    (he : ∀ m, (2*d*w0) * e m ≡ 1 [ZMOD (p:ℤ)^m])
    (x w : ℤ) (hcurve : x^3 - d*w^2 + a*x + b = 0)
    (hx : (p:ℤ) ∣ x - x0) (hw : (p:ℤ) ∣ w - w0) :
    ∀ m, (p:ℤ)^m ∣ (w - w0) - (henselSigma d a b x0 w0 e m).eval (x - x0) := by
  intro m
  induction m with
  | zero => simp [henselSigma]
  | succ m ih =>
      set D0 : ℤ := 2*d*w0
      set t : ℤ := x - x0
      set s : ℤ := w - w0
      set E : ℤ := e (m+1)
      set R : ℤ := (Rpoly d a b x0 w0).eval t
      set Sm : ℤ := (henselSigma d a b x0 w0 e m).eval t
      set Ss : ℤ := (henselSigma d a b x0 w0 e (m+1)).eval t
      have hkey : D0 * s = R - d * s^2 := by
        have hc := hcurve
        simp only [D0, t, s, R, eval_Rpoly]
        nlinarith [hc]
      have hSs : Ss = E * (R - d * Sm^2) := by
        simp only [Ss, E, R, Sm]
        rw [eval_henselSigma_succ]
      have halg : D0 * (s - Ss) = (1 - D0 * E) * (R - d * Sm^2) - d * (s - Sm) * (s + Sm) := by
        rw [hSs]
        nlinarith [hkey]
      have h1 : (p:ℤ)^(m+1) ∣ 1 - D0 * E := by
        have h := he (m+1)
        rw [Int.modEq_iff_dvd] at h
        simpa [D0, E] using h
      have h2 : (p:ℤ)^m ∣ s - Sm := by
        simpa [t, s, Sm] using ih
      have h3 : (p:ℤ) ∣ s + Sm := by
        have hs : (p:ℤ) ∣ s := by simpa [s] using hw
        have hSm : (p:ℤ) ∣ Sm := by
          simpa [t, Sm] using henselSigma_eval_dvd_p p d a b x0 w0 e x w hcurve hx hw m
        exact dvd_add hs hSm
      have hprod : (p:ℤ)^(m+1) ∣ d * (s - Sm) * (s + Sm) := by
        have h2' : (p:ℤ)^(m+1) ∣ (s - Sm) * (p:ℤ) := by
          rw [pow_succ]
          exact mul_dvd_mul h2 dvd_rfl
        have h4 : (s - Sm) * (p:ℤ) ∣ (s - Sm) * (s + Sm) := mul_dvd_mul_left _ h3
        have h5 : (p:ℤ)^(m+1) ∣ (s - Sm) * (s + Sm) := dvd_trans h2' h4
        simpa [mul_assoc] using dvd_mul_of_dvd_right h5 d
      have hD0dvd : (p:ℤ)^(m+1) ∣ D0 * (s - Ss) := by
        rw [halg]
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) hprod
      have hgcd : Int.gcd D0 ((p:ℤ)^(m+1)) = 1 :=
        int_gcd_pow_prime_eq_one p hp D0 hD0 (m+1)
      have hfinal : (p:ℤ)^(m+1) ∣ (s - Ss) :=
        Int.dvd_of_dvd_mul_right_of_gcd_one hD0dvd (by simpa [Int.gcd_comm] using hgcd)
      simpa [t, s, Ss] using hfinal

def basisEvalInt (D : ℕ) (j : Sum (Fin (D+1)) (Fin (D+1))) (x w : ℤ) : ℤ :=
  match j with
  | Sum.inl r => x ^ (r : ℕ)
  | Sum.inr r => x ^ (r : ℕ) * w

def basisPoly (D : ℕ) (x0 w0 : ℤ) (σ : ℤ[X]) :
    Sum (Fin (D+1)) (Fin (D+1)) → ℤ[X] :=
  fun j =>
    match j with
    | Sum.inl r => (C x0 + X) ^ (r : ℕ)
    | Sum.inr r => (C x0 + X) ^ (r : ℕ) * (C w0 + σ)

lemma eval_basisPoly (D : ℕ) (x0 w0 t : ℤ) (σ : ℤ[X])
    (j : Sum (Fin (D+1)) (Fin (D+1))) :
    (basisPoly D x0 w0 σ j).eval t =
      basisEvalInt D j (x0 + t) (w0 + σ.eval t) := by
  cases j with
  | inl r => simp [basisPoly, basisEvalInt]
  | inr r => simp [basisPoly, basisEvalInt]

lemma det_congr_mod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℤ) (p : ℕ) (m : ℕ)
    (h : ∀ i j, ((p:ℤ)^m) ∣ M i j - N i j) :
    ((p:ℤ)^m) ∣ M.det - N.det := by
  classical
  have hMN : M.map (Int.castRingHom (ZMod (p^m))) = N.map (Int.castRingHom (ZMod (p^m))) := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply]
    change ((M i j : ℤ) : ZMod (p^m)) = ((N i j : ℤ) : ZMod (p^m))
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      (by
        have h1 : ((p:ℤ)^m) ∣ N i j - M i j := by
          simpa only [neg_sub] using (dvd_neg.mpr (h i j))
        simpa only [Nat.cast_pow] using h1)
  have hdet : ((M.det : ℤ) : ZMod (p^m)) = ((N.det : ℤ) : ZMod (p^m)) := by
    have h1 := RingHom.map_det (Int.castRingHom (ZMod (p^m))) M
    have h2 := RingHom.map_det (Int.castRingHom (ZMod (p^m))) N
    have h1' : (Int.castRingHom (ZMod (p^m))) M.det =
        (M.map (Int.castRingHom (ZMod (p^m)))).det := by
      simpa only [Int.coe_castRingHom, RingHom.mapMatrix_apply, Matrix.map_apply] using h1
    have h2' : (Int.castRingHom (ZMod (p^m))) N.det =
        (N.map (Int.castRingHom (ZMod (p^m)))).det := by
      simpa only [Int.coe_castRingHom, RingHom.mapMatrix_apply, Matrix.map_apply] using h2
    have hdet := congrArg Matrix.det hMN
    exact h1'.trans (hdet.trans h2'.symm)
  have hzero : ((M.det - N.det : ℤ) : ZMod (p^m)) = 0 := by
    rw [Int.cast_sub, hdet, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero

theorem det_basis_eval_dvd_same_class
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (D : ℕ)
    (hD0 : ¬ (p:ℤ) ∣ 2*d*w0)
    (S : Sum (Fin (D+1)) (Fin (D+1)) → ℤ × ℤ)
    (hcurve : ∀ i, (S i).1^3 - d*(S i).2^2 + a*(S i).1 + b = 0)
    (hx : ∀ i, (p:ℤ) ∣ (S i).1 - x0)
    (hw : ∀ i, (p:ℤ) ∣ (S i).2 - w0) :
    (p:ℤ)^((2*D+2) * (2*D+1) / 2) ∣
      (Matrix.of (fun i j => basisEvalInt D j (S i).1 (S i).2)).det := by
  classical
  let ι := Sum (Fin (D+1)) (Fin (D+1))
  let K : ℕ := Fintype.card ι * (Fintype.card ι - 1) / 2
  have hD0' : ¬ (p:ℤ) ∣ 2*d*w0 := hD0
  choose e he using fun m => exists_inv_mod_pow p hp (2*d*w0) hD0' m
  let σ : ℤ[X] := henselSigma d a b x0 w0 e K
  let t : ι → ℤ := fun i => (S i).1 - x0
  let M : Matrix ι ι ℤ := Matrix.of (fun i j => basisEvalInt D j (S i).1 (S i).2)
  let N : Matrix ι ι ℤ := Matrix.of (fun i j => (basisPoly D x0 w0 σ j).eval (t i))
  have hspec : ∀ i, ((p:ℤ)^K) ∣ (S i).2 - w0 - σ.eval ((S i).1 - x0) := by
    intro i
    exact hensel_sigma_spec p hp d a b x0 w0 hD0 e he (S i).1 (S i).2 (hcurve i) (hx i) (hw i) K
  have hN : ((p:ℤ)^K) ∣ N.det := by
    apply det_poly_eval_dvd p t (fun j => basisPoly D x0 w0 σ j)
    intro i
    exact hx i
  have hcongr : ∀ i j, ((p:ℤ)^K) ∣ M i j - N i j := by
    intro i j
    cases j with
    | inl r =>
        have hMN : M i (Sum.inl r) = N i (Sum.inl r) := by
          simp [M, N, t, basisEvalInt, basisPoly]
        rw [hMN, sub_self]
        exact dvd_zero _
    | inr r =>
        have hdiff : M i (Sum.inr r) - N i (Sum.inr r) =
            (S i).1 ^ (r : ℕ) * ((S i).2 - (w0 + σ.eval ((S i).1 - x0))) := by
          simp [M, N, t, basisEvalInt, basisPoly, mul_sub]
        rw [hdiff]
        apply dvd_mul_of_dvd_right
        simpa only [sub_sub, add_comm, add_left_comm, add_assoc] using hspec i
  have hdiff : ((p:ℤ)^K) ∣ M.det - N.det := det_congr_mod M N p K hcongr
  have hM : ((p:ℤ)^K) ∣ M.det := by
    have := dvd_add hN hdiff
    simpa only [add_sub_cancel] using this
  have hcard : Fintype.card ι = 2*D+2 := by
    simp [ι]
    omega
  have hK : K = (2*D+2) * (2*D+1) / 2 := by
    simp only [K, hcard]
    congr 1
  simpa [M, hK] using hM

def truncPoly (m : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ n ∈ P.support.filter (fun n => n < m), C (P.coeff n) * X ^ n

lemma eval_truncPoly (m : ℕ) (P : ℤ[X]) (t : ℤ) :
    (truncPoly m P).eval t =
      ∑ n ∈ P.support.filter (fun n => n < m), P.coeff n * t ^ n := by
  simp only [truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]

lemma natDegree_truncPoly_lt {m : ℕ} (hm : 1 ≤ m) (P : ℤ[X]) :
    (truncPoly m P).natDegree < m := by
  have hle : (truncPoly m P).natDegree ≤ m - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro n hn
    rw [Finset.mem_filter] at hn
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

lemma dvd_eval_sub_truncPoly (p : ℕ) (t : ℤ) (ht : (p:ℤ) ∣ t) (m : ℕ) (P : ℤ[X]) :
    (p:ℤ)^m ∣ P.eval t - (truncPoly m P).eval t := by
  have hP : P.eval t = ∑ n ∈ P.support, P.coeff n * t ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hτ : (truncPoly m P).eval t =
      ∑ n ∈ P.support.filter (fun n => n < m), P.coeff n * t ^ n :=
    eval_truncPoly m P t
  have hdiff : P.eval t - (truncPoly m P).eval t =
      ∑ n ∈ P.support.filter (fun n => ¬ n < m), P.coeff n * t ^ n := by
    rw [hP, hτ, ← Finset.sum_filter_add_sum_filter_not (s := P.support)
      (p := fun n => n < m) (f := fun n => P.coeff n * t ^ n)]
    exact add_sub_cancel_left _ _
  rw [hdiff]
  apply Finset.dvd_sum
  intro n hn
  rw [Finset.mem_filter] at hn
  have hmn : m ≤ n := by omega
  have htpow : (p:ℤ)^m ∣ t^m := pow_dvd_pow_of_dvd ht m
  have hpow : t^n = t^m * t^(n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left htpow (t ^ (n - m))) (P.coeff n))

lemma exists_hensel_poly_degree_lt (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ)
    (hD0 : ¬ (p:ℤ) ∣ 2*d*w0) (e : ℕ → ℤ)
    (he : ∀ m, 2*d*w0 * e m ≡ 1 [ZMOD (p:ℤ)^m])
    (x w : ℤ) (hcurve : x^3 - d*w^2 + a*x + b = 0)
    (hx : (p:ℤ) ∣ x - x0) (hw : (p:ℤ) ∣ w - w0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ φ : ℤ[X], φ.natDegree < m ∧ (p:ℤ)^m ∣ w - w0 - φ.eval (x - x0) := by
  classical
  let σ : ℤ[X] := henselSigma d a b x0 w0 e m
  let τ : ℤ[X] := truncPoly m σ
  refine ⟨τ, natDegree_truncPoly_lt hm σ, ?_⟩
  have h1 : (p:ℤ)^m ∣ w - w0 - σ.eval (x - x0) :=
    hensel_sigma_spec p hp d a b x0 w0 hD0 e he x w hcurve hx hw m
  have h2 : (p:ℤ)^m ∣ σ.eval (x - x0) - τ.eval (x - x0) :=
    dvd_eval_sub_truncPoly p (x - x0) hx m σ
  have hsum := dvd_add h1 h2
  have hEq : w - w0 - σ.eval (x - x0) +
        (σ.eval (x - x0) - τ.eval (x - x0)) = w - w0 - τ.eval (x - x0) := by
    ring
  rw [hEq] at hsum
  exact hsum

end

end EllipticCoverage.M2PlanarDetClose
