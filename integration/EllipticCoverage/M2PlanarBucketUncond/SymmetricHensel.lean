-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import EllipticCoverage.M2PlanarDetClose.HenselDet
public import EllipticCoverage.M2PlanarBucketB.All

@[expose] public section

/-!
# Basis B: symmetric `x`-Hensel lift and nonsingular residue classes

This file closes the missing nonsingular branch for the planar cubic
`F(x,w) = x^3 - d w^2 + a x + b`.  For a residue class `(x₀,w₀)` modulo a prime
`p` with `p ∤ 3 x₀^2 + a` we build, exactly mirroring
`EllipticCoverage.M2PlanarDetClose.henselSigma`, a polynomial `τ` with

`x ≡ x₀ + τ(w - w₀)  (mod p^m)`

for every integral curve point in the class.  Substituting this into the
Basis B family and applying `det_poly_eval_dvd` gives the determinant
divisibility needed for the same-class bucket bound.

The final theorem of the file removes the branch hypothesis: if
`p ∤ 2 d (4 a^3 + 27 b^2)` then every residue class on the curve is either a
nonsingular `w`-class or a nonsingular `x`-class.
-/

namespace EllipticCoverage.M2PlanarBucketUncond

open Polynomial Finset
open EllipticCoverage.M2PlanarBucketB
open scoped BigOperators

noncomputable section

/-- The symmetric `x`-Hensel remainder: on the curve one has
`(3 x₀^2 + a) t = R(s) - 3 x₀ t^2 - t^3` with `t = x - x₀`, `s = w - w₀`. -/
def RpolyX (d a b x0 w0 : ℤ) : ℤ[X] :=
  C (-(x0^3 - d*w0^2 + a*x0 + b)) + C (2*d*w0) * X + C d * X^2

/-- Newton iteration for the `x`-coordinate. -/
def henselTau (d a b x0 w0 : ℤ) (e : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | m+1 => C (e (m+1)) *
      (RpolyX d a b x0 w0 - C (3*x0) * (henselTau d a b x0 w0 e m)^2
        - (henselTau d a b x0 w0 e m)^3)

lemma eval_RpolyX (d a b x0 w0 s : ℤ) :
    (RpolyX d a b x0 w0).eval s =
      -(x0^3 - d*w0^2 + a*x0 + b) + (2*d*w0)*s + d*s^2 := by
  simp [RpolyX]

lemma eval_henselTau_zero (d a b x0 w0 : ℤ) (e : ℕ → ℤ) (s : ℤ) :
    (henselTau d a b x0 w0 e 0).eval s = 0 := by
  simp [henselTau]

lemma eval_henselTau_succ (d a b x0 w0 : ℤ) (e : ℕ → ℤ) (m : ℕ) (s : ℤ) :
    (henselTau d a b x0 w0 e (m+1)).eval s =
      e (m+1) *
        ((RpolyX d a b x0 w0).eval s
          - 3*x0 * ((henselTau d a b x0 w0 e m).eval s)^2
          - ((henselTau d a b x0 w0 e m).eval s)^3) := by
  simp [henselTau]

/-- The `x`-Hensel correction is always divisible by `p` on a curve class. -/
lemma henselTau_eval_dvd_p (p : ℕ) (d a b x0 w0 : ℤ) (e : ℕ → ℤ)
    (x w : ℤ) (hcurve : x^3 - d*w^2 + a*x + b = 0)
    (hx : (p:ℤ) ∣ x - x0) (hw : (p:ℤ) ∣ w - w0) :
    ∀ m, (p:ℤ) ∣ (henselTau d a b x0 w0 e m).eval (w - w0) := by
  intro m
  induction m with
  | zero => simp [henselTau]
  | succ m ih =>
      rw [eval_henselTau_succ]
      have h0 : (p:ℤ) ∣ x0^3 - d*w0^2 + a*x0 + b :=
        EllipticCoverage.M2PlanarDetClose.F0_dvd_of_same_class
          p d a b x0 w0 x w hcurve hx hw
      have hR : (p:ℤ) ∣ -(x0^3 - d*w0^2 + a*x0 + b)
          + (2*d*w0)*(w - w0) + d*(w - w0)^2 := by
        have h1 : (p:ℤ) ∣ (2*d*w0)*(w - w0) := dvd_mul_of_dvd_right hw _
        have h2 : (p:ℤ) ∣ d*(w - w0)^2 := by
          have hs : (p:ℤ) ∣ (w - w0)^2 := by
            rw [pow_two]; exact dvd_mul_of_dvd_left hw _
          exact dvd_mul_of_dvd_right hs d
        exact dvd_add (dvd_add (dvd_neg.mpr h0) h1) h2
      have hsq : (p:ℤ) ∣ 3*x0 * ((henselTau d a b x0 w0 e m).eval (w - w0))^2 := by
        have hs : (p:ℤ) ∣ ((henselTau d a b x0 w0 e m).eval (w - w0))^2 := by
          rw [pow_two]; exact dvd_mul_of_dvd_left ih _
        exact dvd_mul_of_dvd_right hs (3*x0)
      have hcube : (p:ℤ) ∣ ((henselTau d a b x0 w0 e m).eval (w - w0))^3 := by
        rw [pow_succ]
        exact dvd_mul_of_dvd_left (by rw [pow_two]; exact dvd_mul_of_dvd_left ih _) _
      have hX : (p:ℤ) ∣ -(x0^3 - d*w0^2 + a*x0 + b)
          + (2*d*w0)*(w - w0) + d*(w - w0)^2
          - 3*x0 * ((henselTau d a b x0 w0 e m).eval (w - w0))^2
          - ((henselTau d a b x0 w0 e m).eval (w - w0))^3 :=
        dvd_sub (dvd_sub hR hsq) hcube
      rw [eval_RpolyX]
      exact dvd_mul_of_dvd_right hX (e (m+1))

/-- **Symmetric `x`-Hensel lift.**  If `p ∤ 3 x₀^2 + a` then the `x`
coordinate of every curve point in the residue class `(x₀,w₀)` is
`x₀ + τ(w - w₀)` to `p`-adic accuracy `m`. -/
lemma hensel_tau_spec (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ)
    (hD0 : ¬ (p:ℤ) ∣ (3*x0^2 + a)) (e : ℕ → ℤ)
    (he : ∀ m, (3*x0^2 + a) * e m ≡ 1 [ZMOD (p:ℤ)^m])
    (x w : ℤ) (hcurve : x^3 - d*w^2 + a*x + b = 0)
    (hx : (p:ℤ) ∣ x - x0) (hw : (p:ℤ) ∣ w - w0) :
    ∀ m, (p:ℤ)^m ∣ (x - x0) - (henselTau d a b x0 w0 e m).eval (w - w0) := by
  intro m
  induction m with
  | zero => simp [henselTau]
  | succ m ih =>
      set D0 : ℤ := 3*x0^2 + a
      set t : ℤ := x - x0
      set s : ℤ := w - w0
      set E : ℤ := e (m+1)
      set R : ℤ := (RpolyX d a b x0 w0).eval s
      set Sm : ℤ := (henselTau d a b x0 w0 e m).eval s
      set Ss : ℤ := (henselTau d a b x0 w0 e (m+1)).eval s
      have hkey : D0 * t = R - 3*x0*t^2 - t^3 := by
        have hc := hcurve
        simp only [D0, t, s, R, eval_RpolyX]
        nlinarith [hc]
      have hSs : Ss = E * (R - 3*x0*Sm^2 - Sm^3) := by
        simp only [Ss, E, R, Sm]
        rw [eval_henselTau_succ, eval_RpolyX]
      have halg : D0 * (t - Ss) = (1 - D0 * E) * (R - 3*x0*Sm^2 - Sm^3)
          - 3*x0*(t^2 - Sm^2) - (t^3 - Sm^3) := by
        rw [hSs]
        nlinarith [hkey]
      have h1 : (p:ℤ)^(m+1) ∣ 1 - D0 * E := by
        have h := he (m+1)
        rw [Int.modEq_iff_dvd] at h
        simpa [D0, E] using h
      have h2 : (p:ℤ)^m ∣ t - Sm := by
        simpa [t, s, Sm] using ih
      have h3 : (p:ℤ) ∣ t + Sm := by
        have ht : (p:ℤ) ∣ t := by simpa [t] using hx
        have hSm : (p:ℤ) ∣ Sm := by
          simpa [s, Sm] using
            henselTau_eval_dvd_p p d a b x0 w0 e x w hcurve hx hw m
        exact dvd_add ht hSm
      have h2sq : (p:ℤ)^(m+1) ∣ t^2 - Sm^2 := by
        have hbase : (p:ℤ)^(m+1) ∣ (t - Sm) * (p:ℤ) := by
          rw [pow_succ]
          exact mul_dvd_mul h2 dvd_rfl
        have hfac : (p:ℤ) ∣ t + Sm := h3
        have hmul : (t - Sm) * (p:ℤ) ∣ (t - Sm) * (t + Sm) :=
          mul_dvd_mul_left _ hfac
        have htrans := dvd_trans hbase hmul
        rw [show t^2 - Sm^2 = (t - Sm) * (t + Sm) by ring]
        exact htrans
      have h3cube : (p:ℤ)^(m+1) ∣ t^3 - Sm^3 := by
        have hbase : (p:ℤ)^(m+1) ∣ (t - Sm) * (p:ℤ) := by
          rw [pow_succ]
          exact mul_dvd_mul h2 dvd_rfl
        have ht : (p:ℤ) ∣ t := by simpa [t] using hx
        have hSm : (p:ℤ) ∣ Sm := by
          simpa [s, Sm] using
            henselTau_eval_dvd_p p d a b x0 w0 e x w hcurve hx hw m
        have hfac : (p:ℤ) ∣ t^2 + t*Sm + Sm^2 := by
          have ht2 : (p:ℤ) ∣ t^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left ht _
          have htSm : (p:ℤ) ∣ t*Sm := dvd_mul_of_dvd_left ht _
          have hSm2 : (p:ℤ) ∣ Sm^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hSm _
          exact dvd_add (dvd_add ht2 htSm) hSm2
        have hmul : (t - Sm) * (p:ℤ) ∣ (t - Sm) * (t^2 + t*Sm + Sm^2) :=
          mul_dvd_mul_left _ hfac
        have htrans := dvd_trans hbase hmul
        rw [show t^3 - Sm^3 = (t - Sm) * (t^2 + t*Sm + Sm^2) by ring]
        exact htrans
      have hD0dvd : (p:ℤ)^(m+1) ∣ D0 * (t - Ss) := by
        rw [halg]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left h1 _)
          (dvd_mul_of_dvd_right h2sq (3*x0))) h3cube
      have hgcd : Int.gcd D0 ((p:ℤ)^(m+1)) = 1 :=
        EllipticCoverage.M2PlanarDetClose.int_gcd_pow_prime_eq_one
          p hp D0 hD0 (m+1)
      have hfinal : (p:ℤ)^(m+1) ∣ (t - Ss) :=
        Int.dvd_of_dvd_mul_right_of_gcd_one hD0dvd (by simpa [Int.gcd_comm] using hgcd)
      simpa [t, s, Ss] using hfinal

/-- Basis B polynomials for the `x`-Hensel substitution. -/
def basisBPolyX (E : ℕ) (x0 w0 : ℤ) (τ : ℤ[X]) : BasisBIdx E → ℤ[X] :=
  fun b => (C x0 + τ) ^ bI b * (C w0 + X) ^ bJ b

lemma eval_basisBPolyX (E : ℕ) (x0 w0 t : ℤ) (τ : ℤ[X]) (b : BasisBIdx E) :
    (basisBPolyX E x0 w0 τ b).eval t = basisBEval b (x0 + τ.eval t) (w0 + t) := by
  simp [basisBPolyX, basisBEval]

/-- **Basis B `x`-Hensel divisibility.**  For `k = 3E` points in one residue
class modulo a prime with `p ∤ 3 x₀^2 + a`, the Basis B evaluation determinant
is divisible by `p^{k(k-1)/2}`. -/
theorem det_basisB_eval_dvd_same_class_x
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E : ℕ)
    (hD0 : ¬ (p : ℤ) ∣ 3 * x0^2 + a)
    (S : BasisBIdx E → ℤ × ℤ)
    (hcurve : ∀ i, (S i).1 ^ 3 - d * (S i).2 ^ 2 + a * (S i).1 + b = 0)
    (hx : ∀ i, (p : ℤ) ∣ (S i).1 - x0)
    (hw : ∀ i, (p : ℤ) ∣ (S i).2 - w0) :
    (p : ℤ) ^ (Fintype.card (BasisBIdx E) * (Fintype.card (BasisBIdx E) - 1) / 2) ∣
      (Matrix.of (fun i j => basisBEval j (S i).1 (S i).2)).det := by
  classical
  let ι := BasisBIdx E
  let K : ℕ := Fintype.card ι * (Fintype.card ι - 1) / 2
  choose e he using fun m =>
    EllipticCoverage.M2PlanarDetClose.exists_inv_mod_pow p hp (3*x0^2 + a) hD0 m
  let τ : ℤ[X] := henselTau d a b x0 w0 e K
  let t : ι → ℤ := fun i => (S i).2 - w0
  let M : Matrix ι ι ℤ := Matrix.of (fun i j => basisBEval j (S i).1 (S i).2)
  let N : Matrix ι ι ℤ := Matrix.of (fun i j => (basisBPolyX E x0 w0 τ j).eval (t i))
  have hspec : ∀ i, ((p : ℤ) ^ K) ∣ (S i).1 - x0 - τ.eval ((S i).2 - w0) := by
    intro i
    exact hensel_tau_spec p hp d a b x0 w0 hD0 e he
      (S i).1 (S i).2 (hcurve i) (hx i) (hw i) K
  have hN : ((p : ℤ) ^ K) ∣ N.det := by
    apply EllipticCoverage.M2PlanarDetClose.det_poly_eval_dvd p t
      (fun j => basisBPolyX E x0 w0 τ j)
    intro i
    exact hw i
  have hcongr : ∀ i j, ((p : ℤ) ^ K) ∣ M i j - N i j := by
    intro i j
    by_cases hi : bI j = 0
    · have hMN : M i j = N i j := by
        have ht : w0 + t i = (S i).2 := by simp [t]
        simp [M, N, basisBEval, basisBPolyX, hi, ht]
      rw [hMN, sub_self]
      exact dvd_zero _
    · have hdiff : M i j - N i j =
          ((S i).1 ^ bI j - (x0 + τ.eval (t i)) ^ bI j) * (S i).2 ^ bJ j := by
        have ht : w0 + t i = (S i).2 := by simp [t]
        simp [M, N, basisBEval, basisBPolyX, ht]
        ring
      rw [hdiff]
      apply dvd_mul_of_dvd_left
      have hbase : ((p : ℤ) ^ K) ∣ (S i).1 - (x0 + τ.eval (t i)) := by
        rw [show (S i).1 - (x0 + τ.eval (t i)) =
            (S i).1 - x0 - τ.eval (t i) by ring]
        exact hspec i
      exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)
  have hdiff : ((p : ℤ) ^ K) ∣ M.det - N.det :=
    EllipticCoverage.M2PlanarDetClose.det_congr_mod M N p K hcongr
  have hM : ((p : ℤ) ^ K) ∣ M.det := by
    have := dvd_add hN hdiff
    simpa only [add_sub_cancel] using this
  simpa [M, ι, K] using hM

/-- `x`-branch version of `det_basisB_eq_zero_of_dvd_of_abs_lt`. -/
theorem det_basisB_eq_zero_of_dvd_of_abs_lt_x
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E : ℕ)
    (hD0 : ¬ (p : ℤ) ∣ 3 * x0^2 + a)
    (X W : BasisBIdx E → ℤ)
    (hcurve : ∀ i, X i ^ 3 - d * W i ^ 2 + a * X i + b = 0)
    (hx : ∀ i, (p : ℤ) ∣ X i - x0)
    (hw : ∀ i, (p : ℤ) ∣ W i - w0)
    (H : ℚ) (hH : 1 ≤ H)
    (hX : ∀ i, |(X i : ℚ)| ≤ H) (hW : ∀ i, |(W i : ℚ)| ≤ H)
    (hsmall : (Nat.factorial (Fintype.card (BasisBIdx E)) : ℚ) *
        H ^ (∑ j : BasisBIdx E, basisBDeg j) <
      (p : ℚ) ^ (Fintype.card (BasisBIdx E) *
        (Fintype.card (BasisBIdx E) - 1) / 2)) :
    (Matrix.of (fun i j => (X i : ℚ) ^ bI j * (W i : ℚ) ^ bJ j)).det = 0 := by
  classical
  let k := Fintype.card (BasisBIdx E)
  let Kexp := k * (k - 1) / 2
  let Mint : Matrix (BasisBIdx E) (BasisBIdx E) ℤ :=
    Matrix.of (fun i j => basisBEval j (X i) (W i))
  let Mrat : Matrix (BasisBIdx E) (BasisBIdx E) ℚ :=
    Matrix.of (fun i j => (X i : ℚ) ^ bI j * (W i : ℚ) ^ bJ j)
  have hdiv : (p : ℤ) ^ Kexp ∣ Mint.det := by
    simpa [Mint, Kexp, k, basisBEval] using
      det_basisB_eval_dvd_same_class_x p hp d a b x0 w0 E hD0
        (fun i => (X i, W i)) (fun i => hcurve i) (fun i => hx i) (fun i => hw i)
  have hcast : Mrat.det = (Mint.det : ℚ) := by
    have h := ((Int.castRingHom ℚ).map_det Mint).symm
    have hmap : (Int.castRingHom ℚ).mapMatrix Mint = Mrat := by
      ext i j
      simp [Mint, Mrat, basisBEval, Int.cast_pow]
    rwa [hmap] at h
  have hbound : |Mrat.det| ≤
      (Nat.factorial k : ℚ) * H ^ (∑ j : BasisBIdx E, basisBDeg j) := by
    simpa [k] using abs_det_basisB_le (fun i => (X i : ℚ)) (fun i => (W i : ℚ)) H hH hX hW
  have hratlt : |Mrat.det| < (p : ℚ) ^ Kexp := by
    exact lt_of_le_of_lt hbound (by simpa [k, Kexp] using hsmall)
  have hintlt : |Mint.det| < (p : ℤ) ^ Kexp := by
    have hratlt' : (|Mint.det| : ℚ) < ((p : ℤ) ^ Kexp : ℚ) := by
      have h1 : (|Mint.det| : ℚ) = |Mrat.det| := by
        simp only [← hcast]
      rw [h1]
      simpa [Int.cast_pow] using hratlt
    exact_mod_cast hratlt'
  have hqpos : (0 : ℤ) < (p : ℤ) ^ Kexp := by
    exact pow_pos (by exact_mod_cast hp.pos) _
  have hzero : Mint.det = 0 := int_eq_zero_of_dvd_of_abs_lt hqpos hdiv hintlt
  rw [hcast, hzero]
  norm_num

/-- **`x`-branch same-class bucket bound.** -/
theorem card_basisB_le_of_same_class_hensel_x
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E : ℕ)
    (hE : 2 ≤ E) (hd : d ≠ 0)
    (hD0 : ¬ (p : ℤ) ∣ 3 * x0^2 + a)
    (S : Finset (ℤ × ℤ))
    (hF : ∀ q : ℤ × ℤ, q ∈ S → q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0)
    (hx : ∀ q : ℤ × ℤ, q ∈ S → (p : ℤ) ∣ q.1 - x0)
    (hw : ∀ q : ℤ × ℤ, q ∈ S → (p : ℤ) ∣ q.2 - w0)
    (H : ℚ) (hH : 1 ≤ H)
    (hcoord : ∀ q : ℤ × ℤ, q ∈ S → |(q.1 : ℚ)| ≤ H ∧ |(q.2 : ℚ)| ≤ H)
    (hsmall : (Nat.factorial (Fintype.card (BasisBIdx E)) : ℚ) *
        H ^ (∑ j : BasisBIdx E, basisBDeg j) <
      (p : ℚ) ^ (Fintype.card (BasisBIdx E) *
        (Fintype.card (BasisBIdx E) - 1) / 2)) :
    S.card ≤ 2 * (2 * (3 * E + 2) + 3) := by
  classical
  apply card_basisB_le_of_same_class E a b d hE hd S hF
  intro r hr
  exact det_basisB_eq_zero_of_dvd_of_abs_lt_x p hp d a b x0 w0 E hD0
    (fun i => (r i).1.1) (fun i => (r i).1.2)
    (fun i => hF (r i).1 (r i).2)
    (fun i => hx (r i).1 (r i).2)
    (fun i => hw (r i).1 (r i).2)
    H hH (fun i => (hcoord (r i).1 (r i).2).1)
    (fun i => (hcoord (r i).1 (r i).2).2) hsmall

/-- The corrected polynomial identity: `4 a^3 + 27 b^2` is a combination of
`f = x^3 + a x + b` and `f' = 3 x^2 + a`. -/
lemma four_a_cubed_add_27_b_sq_eq (a b x : ℤ) :
    4*a^3 + 27*b^2 =
      (27*b - 18*a*x) * (x^3 + a*x + b) +
        (4*a^2 + 6*a*x^2 - 9*b*x) * (3*x^2 + a) := by
  ring

/-- **Nonsingular residue-class bound.**  If `p ∤ 2 d (4 a^3 + 27 b^2)` and
`k! * H^Σ < p^K`, then every residue class on the curve is either a
nonsingular `w`-class or a nonsingular `x`-class, and consequently has at most
`2 (2 (3E+2) + 3)` points. -/
theorem card_basisB_le_of_same_class_nonsingular
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E : ℕ)
    (hE : 2 ≤ E) (hd : d ≠ 0)
    (hbad : ¬ (p : ℤ) ∣ 2*d*(4*a^3 + 27*b^2))
    (hF0 : (p : ℤ) ∣ x0^3 - d*w0^2 + a*x0 + b)
    (S : Finset (ℤ × ℤ))
    (hF : ∀ q : ℤ × ℤ, q ∈ S → q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0)
    (hx : ∀ q : ℤ × ℤ, q ∈ S → (p : ℤ) ∣ q.1 - x0)
    (hw : ∀ q : ℤ × ℤ, q ∈ S → (p : ℤ) ∣ q.2 - w0)
    (H : ℚ) (hH : 1 ≤ H)
    (hcoord : ∀ q : ℤ × ℤ, q ∈ S → |(q.1 : ℚ)| ≤ H ∧ |(q.2 : ℚ)| ≤ H)
    (hsmall : (Nat.factorial (Fintype.card (BasisBIdx E)) : ℚ) *
        H ^ (∑ j : BasisBIdx E, basisBDeg j) <
      (p : ℚ) ^ (Fintype.card (BasisBIdx E) *
        (Fintype.card (BasisBIdx E) - 1) / 2)) :
    S.card ≤ 2 * (2 * (3 * E + 2) + 3) := by
  classical
  have hpprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2d : ¬ (p : ℤ) ∣ 2*d := by
    intro h
    exact hbad (by simpa [mul_assoc] using
      dvd_mul_of_dvd_left h (4*a^3 + 27*b^2))
  have hpdisc : ¬ (p : ℤ) ∣ 4*a^3 + 27*b^2 := by
    intro h
    exact hbad (by simpa [mul_assoc] using
      dvd_mul_of_dvd_right h (2*d))
  by_cases hw0 : (p : ℤ) ∣ 2*d*w0
  · have hD0x : ¬ (p : ℤ) ∣ 3*x0^2 + a := by
      intro hD0
      have hw0' : (p : ℤ) ∣ w0 := by
        rcases hpprime.dvd_or_dvd hw0 with h | h
        · exact absurd h hp2d
        · exact h
      have hbase : (p : ℤ) ∣ x0^3 + a*x0 + b := by
        have hd2 : (p : ℤ) ∣ d*w0^2 := by
          have hw2 : (p : ℤ) ∣ w0^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hw0' _
          exact dvd_mul_of_dvd_right hw2 d
        have hsub : (p : ℤ) ∣ (x0^3 - d*w0^2 + a*x0 + b) + d*w0^2 := by
          exact dvd_add hF0 hd2
        simpa [sub_add_cancel, add_assoc, add_comm, add_left_comm] using hsub
      have hdisc : (p : ℤ) ∣ 4*a^3 + 27*b^2 := by
        have hid := four_a_cubed_add_27_b_sq_eq a b x0
        rw [hid]
        exact dvd_add
          (dvd_mul_of_dvd_right hbase (27*b - 18*a*x0))
          (dvd_mul_of_dvd_right hD0 (4*a^2 + 6*a*x0^2 - 9*b*x0))
      exact hpdisc hdisc
    exact card_basisB_le_of_same_class_hensel_x p hp d a b x0 w0 E hE hd hD0x
      S hF hx hw H hH hcoord hsmall
  · exact card_basisB_le_of_same_class_hensel p hp d a b x0 w0 E hE hd hw0
      S hF hx hw H hH hcoord hsmall

/-- At `E = 30`, the nonsingular bucket has at most `374` points. -/
theorem card_basisB_le_thirty_of_same_class_nonsingular
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ)
    (hd : d ≠ 0)
    (hbad : ¬ (p : ℤ) ∣ 2*d*(4*a^3 + 27*b^2))
    (hF0 : (p : ℤ) ∣ x0^3 - d*w0^2 + a*x0 + b)
    (S : Finset (ℤ × ℤ))
    (hF : ∀ q : ℤ × ℤ, q ∈ S → q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0)
    (hx : ∀ q : ℤ × ℤ, q ∈ S → (p : ℤ) ∣ q.1 - x0)
    (hw : ∀ q : ℤ × ℤ, q ∈ S → (p : ℤ) ∣ q.2 - w0)
    (H : ℚ) (hH : 1 ≤ H)
    (hcoord : ∀ q : ℤ × ℤ, q ∈ S → |(q.1 : ℚ)| ≤ H ∧ |(q.2 : ℚ)| ≤ H)
    (hsmall : (Nat.factorial (Fintype.card (BasisBIdx 30)) : ℚ) *
        H ^ (∑ j : BasisBIdx 30, basisBDeg j) <
      (p : ℚ) ^ (Fintype.card (BasisBIdx 30) *
        (Fintype.card (BasisBIdx 30) - 1) / 2)) :
    S.card ≤ 374 := by
  have h := card_basisB_le_of_same_class_nonsingular p hp d a b x0 w0 30
    (by norm_num) hd hbad hF0 S hF hx hw H hH hcoord hsmall
  norm_num at h ⊢
  exact h

end

end EllipticCoverage.M2PlanarBucketUncond
