-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import EllipticCoverage.M2PlanarDetClose.HenselDet
public import EllipticCoverage.M2PlanarBucketB.BasisBAndBezout

@[expose] public section

/-!
# Basis B: Hensel determinant divisibility and the Leibniz box bound

This file specialises the already-proved Hensel determinant divisibility
`EllipticCoverage.M2PlanarDetClose.det_poly_eval_dvd` to the Basis B monomial
family

`φ_b(t) = (x₀ + t)^{i_b} * (w₀ + σ(t))^{j_b}`.

It also proves the permutation (Leibniz) box bound

`|det M| ≤ k! * H^{Σ_deg(E)}`,

where `Σ_deg(E) = ∑_b (i_b + j_b)` is the total degree of Basis B.
The rank-amplification and prime-selection assembly steps are completed in
`RankAmplification.lean` and `BucketAssembly.lean`; the purely arithmetic input
for the final saving is in `BasisBAndBezout.lean`.
-/

namespace EllipticCoverage.M2PlanarBucketB

open Polynomial Finset Matrix
open scoped BigOperators

noncomputable section

/-- The Basis B polynomial family `φ_b(t) = (x₀+t)^i (w₀+σ(t))^j`. -/
def basisBPoly (E : ℕ) (x0 w0 : ℤ) (σ : ℤ[X]) : BasisBIdx E → ℤ[X] :=
  fun b => (C x0 + X) ^ bI b * (C w0 + σ) ^ bJ b

/-- Evaluation of the Basis B polynomial family at `t = x - x₀`. -/
lemma eval_basisBPoly (E : ℕ) (x0 w0 t : ℤ) (σ : ℤ[X]) (b : BasisBIdx E) :
    (basisBPoly E x0 w0 σ b).eval t = basisBEval b (x0 + t) (w0 + σ.eval t) := by
  simp [basisBPoly, basisBEval]

/-- **Basis B Hensel divisibility.**  For `k = 3E` points in one residue class
`(x₀,w₀)` modulo a prime `p ∤ 2 d w₀`, the determinant of the Basis B
evaluation matrix is divisible by `p^{k(k-1)/2}`. -/
theorem det_basisB_eval_dvd_same_class
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E : ℕ)
    (hD0 : ¬ (p : ℤ) ∣ 2 * d * w0)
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
    EllipticCoverage.M2PlanarDetClose.exists_inv_mod_pow p hp (2 * d * w0) hD0 m
  let σ : ℤ[X] := EllipticCoverage.M2PlanarDetClose.henselSigma d a b x0 w0 e K
  let t : ι → ℤ := fun i => (S i).1 - x0
  let M : Matrix ι ι ℤ := Matrix.of (fun i j => basisBEval j (S i).1 (S i).2)
  let N : Matrix ι ι ℤ := Matrix.of (fun i j => (basisBPoly E x0 w0 σ j).eval (t i))
  have hspec : ∀ i, ((p : ℤ) ^ K) ∣ (S i).2 - w0 - σ.eval ((S i).1 - x0) := by
    intro i
    exact EllipticCoverage.M2PlanarDetClose.hensel_sigma_spec p hp d a b x0 w0 hD0 e he
      (S i).1 (S i).2 (hcurve i) (hx i) (hw i) K
  have hN : ((p : ℤ) ^ K) ∣ N.det := by
    apply EllipticCoverage.M2PlanarDetClose.det_poly_eval_dvd p t (fun j => basisBPoly E x0 w0 σ j)
    intro i
    exact hx i
  have hcongr : ∀ i j, ((p : ℤ) ^ K) ∣ M i j - N i j := by
    intro i j
    by_cases hj : bJ j = 0
    · have hMN : M i j = N i j := by
        simp [M, N, t, basisBEval, basisBPoly, hj]
      rw [hMN, sub_self]
      exact dvd_zero _
    · -- expand `(w0 + σ)^j - (w0 + (w-w0))^j` via the Hensel congruence
      have hdiff : M i j - N i j =
          (S i).1 ^ bI j * ((S i).2 ^ bJ j - (w0 + σ.eval ((S i).1 - x0)) ^ bJ j) := by
        simp [M, N, t, basisBEval, basisBPoly]
        ring
      rw [hdiff]
      apply dvd_mul_of_dvd_right
      have hbase : ((p : ℤ) ^ K) ∣ (S i).2 - (w0 + σ.eval ((S i).1 - x0)) := by
        rw [show (S i).2 - (w0 + σ.eval ((S i).1 - x0)) =
            (S i).2 - w0 - σ.eval ((S i).1 - x0) by ring]
        exact hspec i
      exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)
  have hdiff : ((p : ℤ) ^ K) ∣ M.det - N.det :=
    EllipticCoverage.M2PlanarDetClose.det_congr_mod M N p K hcongr
  have hM : ((p : ℤ) ^ K) ∣ M.det := by
    have := dvd_add hN hdiff
    simpa only [add_sub_cancel] using this
  simpa [M, ι, K] using hM

/-- **Leibniz determinant bound.**  If the `j`-th column of `M` is bounded by
`H^{d j}`, then `|det M| ≤ k! * H^{∑ j, d j}`. -/
theorem leibniz_det_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (d : ι → ℕ) (H : ℚ) (_hH : 1 ≤ H)
    (hM : ∀ i j, |M i j| ≤ H ^ d j) :
    |M.det| ≤ (Nat.factorial (Fintype.card ι) : ℚ) * H ^ (∑ j, d j) := by
  classical
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤˣ) : ℚ) * ∏ i, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤˣ) : ℚ) * ∏ i, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, |M (σ i) i| := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [abs_mul, Finset.abs_prod]
          have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℚ)| = 1 := by
            exact_mod_cast Equiv.Perm.sign_abs σ
          rw [hs, one_mul]
    _ ≤ ∑ σ : Equiv.Perm ι, ∏ i, H ^ d i := by
          apply Finset.sum_le_sum
          intro σ _
          exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
    _ = ∑ σ : Equiv.Perm ι, H ^ (∑ i, d i) := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.prod_pow_eq_pow_sum]
    _ = (Nat.factorial (Fintype.card ι) : ℚ) * H ^ (∑ j, d j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- A Basis B monomial evaluated at `(x,w)` is bounded by `H^{i+j}`. -/
lemma abs_basisBEval_le {E : ℕ} (b : BasisBIdx E) (H : ℚ) (hH : 1 ≤ H)
    (x w : ℚ) (hx : |x| ≤ H) (hw : |w| ≤ H) :
    |x ^ bI b * w ^ bJ b| ≤ H ^ basisBDeg b := by
  rw [abs_mul, abs_pow, abs_pow]
  have hH0 : 0 ≤ H := by linarith
  have hmul : |x| * |w| ≤ H * H :=
    mul_le_mul hx hw (abs_nonneg w) (le_trans (abs_nonneg x) hx)
  calc
    |x| ^ bI b * |w| ^ bJ b
        ≤ H ^ bI b * H ^ bJ b := by
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx _)
            (pow_le_pow_left₀ (abs_nonneg w) hw _) (pow_nonneg (abs_nonneg w) _) (pow_nonneg hH0 _)
    _ = H ^ basisBDeg b := by rw [← pow_add]; rfl

/-- **Basis B box bound.**  For points `(X i, W i)` with coordinates bounded by
`H ≥ 1`, the Basis B evaluation determinant is at most
`k! * H^{Σ_deg(E)}`. -/
theorem abs_det_basisB_le {E : ℕ} (X W : BasisBIdx E → ℚ) (H : ℚ) (hH : 1 ≤ H)
    (hX : ∀ i, |X i| ≤ H) (hW : ∀ i, |W i| ≤ H) :
    |(Matrix.of (fun i j => X i ^ bI j * W i ^ bJ j)).det| ≤
      (Nat.factorial (Fintype.card (BasisBIdx E)) : ℚ) *
        H ^ (∑ j : BasisBIdx E, basisBDeg j) := by
  apply leibniz_det_bound _ basisBDeg H hH
  intro i j
  exact abs_basisBEval_le j H hH (X i) (W i) (hX i) (hW i)

/-- At `E = 30`, the Leibniz exponent is `1394`. -/
theorem leibniz_exponent_thirty :
    (∑ j : BasisBIdx 30, basisBDeg j) = 1394 := sum_deg_thirty

end

end EllipticCoverage.M2PlanarBucketB
