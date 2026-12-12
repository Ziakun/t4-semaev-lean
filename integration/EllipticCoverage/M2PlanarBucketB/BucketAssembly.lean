-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M2PlanarBucketB.BasisBBezoutBound
public import EllipticCoverage.M2PlanarBucketB.RankAmplification
public import EllipticCoverage.M2PlanarBucketB.HenselAndBucket

@[expose] public section

/-!
# Basis B: from vanishing maximal minors to a Bezout bound

If every maximal minor of the Basis B evaluation matrix vanishes on a finite
set of curve points, then the rank-amplification lemma produces a nonzero
kernel form, and the Basis B Bezout bound controls the set.
-/

namespace EllipticCoverage.M2PlanarBucketB

open Matrix
open scoped Matrix

noncomputable section


/-- An integer divisible by a positive integer but smaller in absolute value
must vanish. -/
theorem int_eq_zero_of_dvd_of_abs_lt {z q : ℤ} (hq : 0 < q)
    (hdvd : q ∣ z) (hlt : |z| < q) : z = 0 := by
  by_contra hz
  have hnat : q.natAbs ∣ z.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hle_nat : q.natAbs ≤ z.natAbs := Nat.le_of_dvd hpos hnat
  have hle : q ≤ |z| := by
    have h1 : (q.natAbs : ℤ) ≤ (z.natAbs : ℤ) := by exact_mod_cast hle_nat
    rw [Int.natAbs_of_nonneg (le_of_lt hq)] at h1
    rwa [Int.abs_eq_natAbs]
  linarith


/-- **Divisibility plus box bound gives a vanishing determinant.**  For a
Basis B family in one residue class modulo `p ∤ 2 d w₀`, if the box bound
`k! * H^{Σ_deg}` is strictly below `p^{k(k-1)/2}`, then the determinant
vanishes. -/
theorem det_basisB_eq_zero_of_dvd_of_abs_lt
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E : ℕ)
    (hD0 : ¬ (p : ℤ) ∣ 2 * d * w0)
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
      det_basisB_eval_dvd_same_class p hp d a b x0 w0 E hD0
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

/-- **From maximal minors to a Bezout bound.**  If every Basis B maximal minor
vanishes on a finite set `S` of curve points, then `S.card` is at most the
Basis B Bezout bound. -/
theorem card_basisB_le_of_all_minors_zero
    {K : Type*} [Field K] [DecidableEq K] (E : ℕ) (a b d : K)
    (hE : 2 ≤ E) (hd : d ≠ 0)
    (S : Finset (K × K))
    (hF : ∀ p : K × K, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (hminor : ∀ r : BasisBIdx E → {p : K × K // p ∈ S}, Function.Injective r →
      (Matrix.of (fun i j => (r i).1.1 ^ bI j * (r i).1.2 ^ bJ j)).det = 0) :
    S.card ≤ 2 * (2 * (3 * E + 2) + 3) := by
  classical
  let A : Matrix {p : K × K // p ∈ S} (BasisBIdx E) K :=
    Matrix.of (fun i j => i.1.1 ^ bI j * i.1.2 ^ bJ j)
  have hminorA : ∀ r : BasisBIdx E → {p : K × K // p ∈ S}, Function.Injective r →
      (A.submatrix r id).det = 0 := by
    intro r hr
    simpa [A, Matrix.submatrix] using hminor r hr
  obtain ⟨v, hvne, hvzero⟩ :=
    exists_mulVec_eq_zero_of_forall_det_submatrix_eq_zero A hminorA
  have hv : ∃ t, v t ≠ 0 := by
    by_contra h
    apply hvne
    funext t
    by_contra ht
    exact h ⟨t, ht⟩
  apply card_basisB_zeros_le E a b d v hE hd hv S hF
  intro p hp
  have h := congrFun hvzero ⟨p, hp⟩
  simpa [A, Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc] using h


/-- **Integer-point form of the assembly.**  A finite set of integral curve
points in one residue class, whose Basis B maximal minors all vanish, is
bounded by the Basis B Bezout bound. -/
theorem card_basisB_le_of_same_class
    (E : ℕ) (a b d : ℤ) (hE : 2 ≤ E) (hd : d ≠ 0)
    (S : Finset (ℤ × ℤ))
    (hF : ∀ p : ℤ × ℤ, p ∈ S → p.1 ^ 3 - d * p.2 ^ 2 + a * p.1 + b = 0)
    (hminor : ∀ r : BasisBIdx E → {p : ℤ × ℤ // p ∈ S}, Function.Injective r →
      (Matrix.of (fun i j => ((r i).1.1 : ℚ) ^ bI j * ((r i).1.2 : ℚ) ^ bJ j)).det = 0) :
    S.card ≤ 2 * (2 * (3 * E + 2) + 3) := by
  classical
  let A : Matrix {p : ℤ × ℤ // p ∈ S} (BasisBIdx E) ℚ :=
    Matrix.of (fun i j => (i.1.1 : ℚ) ^ bI j * (i.1.2 : ℚ) ^ bJ j)
  have hminorA : ∀ r : BasisBIdx E → {p : ℤ × ℤ // p ∈ S}, Function.Injective r →
      (A.submatrix r id).det = 0 := by
    intro r hr
    simpa [A, Matrix.submatrix] using hminor r hr
  obtain ⟨v, hvne, hvzero⟩ :=
    exists_mulVec_eq_zero_of_forall_det_submatrix_eq_zero A hminorA
  have hv : ∃ t, v t ≠ 0 := by
    by_contra h
    apply hvne
    funext t
    by_contra ht
    exact h ⟨t, ht⟩
  have hG : ∀ p : ℤ × ℤ, p ∈ S →
      (∑ t, v t * (p.1 : ℚ) ^ bI t * (p.2 : ℚ) ^ bJ t) = 0 := by
    intro p hp
    have h := congrFun hvzero ⟨p, hp⟩
    simpa [A, Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc] using h
  let emb : ℤ × ℤ → ℚ × ℚ := fun p => ((p.1 : ℚ), (p.2 : ℚ))
  have hemb : Function.Injective emb := by
    intro p q h
    have h1 : (p.1 : ℚ) = (q.1 : ℚ) := congrArg Prod.fst h
    have h2 : (p.2 : ℚ) = (q.2 : ℚ) := congrArg Prod.snd h
    ext
    · exact_mod_cast h1
    · exact_mod_cast h2
  have hF' : ∀ q : ℚ × ℚ, q ∈ S.image emb →
      q.1 ^ 3 - (d : ℚ) * q.2 ^ 2 + (a : ℚ) * q.1 + (b : ℚ) = 0 := by
    intro q hq
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hq
    have h := hF p hpS
    dsimp [emb]
    exact_mod_cast h
  have hG' : ∀ q : ℚ × ℚ, q ∈ S.image emb →
      (∑ t, v t * q.1 ^ bI t * q.2 ^ bJ t) = 0 := by
    intro q hq
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hq
    simpa using hG p hpS
  have hle := card_basisB_zeros_le E (a : ℚ) (b : ℚ) (d : ℚ) v hE
    (by exact_mod_cast hd) hv (S.image emb) hF' hG'
  rwa [Finset.card_image_of_injective S hemb] at hle


/-- **Same-residue-class bucket bound.**  For integral curve points in one
residue class modulo `p ∤ 2 d w₀`, coordinates bounded by `H`, and
`k! * H^{Σ_deg} < p^{k(k-1)/2}`, the Basis B Bezout bound applies. -/
theorem card_basisB_le_of_same_class_hensel
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ) (E : ℕ)
    (hE : 2 ≤ E) (hd : d ≠ 0)
    (hD0 : ¬ (p : ℤ) ∣ 2 * d * w0)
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
  exact det_basisB_eq_zero_of_dvd_of_abs_lt p hp d a b x0 w0 E hD0
    (fun i => (r i).1.1) (fun i => (r i).1.2)
    (fun i => hF (r i).1 (r i).2)
    (fun i => hx (r i).1 (r i).2)
    (fun i => hw (r i).1 (r i).2)
    H hH (fun i => (hcoord (r i).1 (r i).2).1)
    (fun i => (hcoord (r i).1 (r i).2).2) hsmall


/-- At `E = 30`, the same-class bucket has at most `374` points. -/
theorem card_basisB_le_thirty_of_same_class_hensel
    (p : ℕ) (hp : p.Prime) (d a b x0 w0 : ℤ)
    (hd : d ≠ 0) (hD0 : ¬ (p : ℤ) ∣ 2 * d * w0)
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
  have h := card_basisB_le_of_same_class_hensel p hp d a b x0 w0 30
    (by norm_num) hd hD0 S hF hx hw H hH hcoord hsmall
  norm_num at h ⊢
  exact h

end

end EllipticCoverage.M2PlanarBucketB
