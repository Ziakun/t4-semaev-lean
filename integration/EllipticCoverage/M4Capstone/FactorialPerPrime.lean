-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana's overnight Lean jobs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: local-brain, job ec-cov-m4-factorial-perprime-ds

Per-prime deterministic factorial leading-term and uniqueness transfer
(Milestone 4, Wave 4D-2a).
-/
module

public import EllipticCoverage.M4Collisions.ConcreteDyadicCollisions
public import EllipticCoverage.M4Energy.ConcreteDyadicEnergy
public import EllipticCoverage.M4Core.CurveModel
public import EllipticCoverage.Composition.Coverage
public import EllipticCoverage.M1CleanTransfer.WordTransfer
public import EllipticCoverage.M1FactorialWords.CleanWords

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

namespace EllipticCoverage.M4Capstone

open Finset

attribute [local instance] Classical.propDecidable

/-! ## The ordered-word sumset and the multiset sumset -/

/-- The ordered-word sumset `Composition.mF` and the multiset sumset
`M1FactorialWords.mSumset` coincide, hence have equal cardinality.  This is the
`Fintype`-free version of `M4Core.mF_eq_mSumset`. -/
theorem mF_eq_mSumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (r : ℕ) :
    Composition.mF F r = M1FactorialWords.mSumset F r := by
  apply Finset.Subset.antisymm
  · intro y hy
    have hy' : y ∈ Composition.multisetSums F r :=
      Composition.mF_subset_multisetSums F r hy
    rw [Composition.multisetSums, Finset.mem_image] at hy'
    obtain ⟨f, hf, hsum⟩ := hy'
    obtain ⟨hfm, hsup⟩ := Finset.mem_finsuppAntidiag.1 hf
    have hcard : (Finsupp.toMultiset f).card = r := by
      rw [Finsupp.card_toMultiset]
      have h2 : f.sum (fun _ => id) = ∑ a ∈ f.support, f a := by
        rw [Finsupp.sum]; rfl
      rw [h2, ← hfm]
      exact Finset.sum_subset hsup
        (fun a _ haf => Finsupp.notMem_support_iff.1 haf)
    rw [M1FactorialWords.mSumset, Finset.mem_image]
    refine ⟨Sym.mk (Finsupp.toMultiset f) hcard, ?_, ?_⟩
    · rw [Finset.mem_sym_iff]
      intro a ha
      change a ∈ Finsupp.toMultiset f at ha
      exact hsup ((Finsupp.mem_toMultiset f a).1 ha)
    · simpa using hsum
  · intro y hy
    rw [M1FactorialWords.mSumset, Finset.mem_image] at hy
    obtain ⟨s, hs, hsum⟩ := hy
    refine Composition.multisetSums_subset_mF F r ?_
    rw [Composition.multisetSums, Finset.mem_image]
    refine ⟨Multiset.toFinsupp (s : Multiset G), ?_, ?_⟩
    · rw [Finset.mem_finsuppAntidiag]
      constructor
      · have hsub : (s : Multiset G).toFinset ⊆ F := by
          intro a ha
          exact Finset.mem_sym_iff.1 hs a (Multiset.mem_toFinset.1 ha)
        rw [← Finset.sum_subset hsub (fun a _ haf => by
          rw [Multiset.toFinsupp_apply]
          exact Multiset.count_eq_zero.2 (fun hc => haf (Multiset.mem_toFinset.2 hc)))]
        calc ∑ a ∈ (s : Multiset G).toFinset,
              (Multiset.toFinsupp (s : Multiset G)) a
            = ∑ a ∈ (s : Multiset G).toFinset, (s : Multiset G).count a := by
                simp [Multiset.toFinsupp_apply]
          _ = (s : Multiset G).card := Multiset.toFinset_sum_count_eq _
          _ = r := Sym.card_coe
      · rw [Multiset.toFinsupp_support]
        intro a ha
        exact Finset.mem_sym_iff.1 hs a (Multiset.mem_toFinset.1 ha)
    · rw [Multiset.toFinsupp_toMultiset]
      exact hsum

/-- Theorem 1: the ordered-word sumset and the multiset sumset have the same
cardinality, without assuming `[Fintype G]`. -/
theorem mF_card_eq_mSumset_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (r : ℕ) :
    (Composition.mF F r).card = (M1FactorialWords.mSumset F r).card := by
  rw [mF_eq_mSumset]

/-! ## The `r = 1` base case -/

/-- The ordered-word sumset at `r = 1` is `F` itself. -/
lemma mF_one {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G) :
    Composition.mF F 1 = F := by
  ext x
  rw [Composition.mF, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h := (Fintype.mem_piFinset.1 ht) (0 : Fin 1)
    simpa using h
  · intro hx
    refine ⟨fun _ => x, Fintype.mem_piFinset.2 (fun _ => hx), ?_⟩
    simp

/-- The multiset sumset at `r = 1` is `F` itself. -/
lemma mSumset_one {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G) :
    M1FactorialWords.mSumset F 1 = F := by
  ext x
  rw [M1FactorialWords.mSumset, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_sym_iff] at hs
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (Sym.card_coe (s := s))
    have has : a ∈ (s : Multiset G) := by rw [ha]; simp
    have hmem : a ∈ F := hs a has
    simpa [ha] using hmem
  · intro hx
    refine ⟨Sym.mk ({x} : Multiset G) (by simp), ?_, by simp⟩
    rw [Finset.mem_sym_iff]
    intro a ha
    change a ∈ ({x} : Multiset G) at ha
    rw [Multiset.mem_singleton] at ha
    simpa [ha] using hx

/-- The cardinality of `F.sym 1` is `F.card`, without any `Fintype` assumption. -/
lemma sym_one_card {G : Type*} [DecidableEq G] (F : Finset G) :
    (F.sym 1).card = F.card := by
  symm
  refine Finset.card_bij (fun x _ => Sym.mk ({x} : Multiset G) (by simp)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sym_iff]
    intro a ha
    change a ∈ ({x} : Multiset G) at ha
    rw [Multiset.mem_singleton] at ha
    simpa [ha] using hx
  · intro x _ y _ h
    have h' := congrArg (fun s : Sym G 1 => (s : Multiset G)) h
    simpa using h'
  · intro s hs
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 (Sym.card_coe (s := s))
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_sym_iff] at hs
      refine hs x ?_
      change x ∈ (s : Multiset G)
      rw [hx]; simp
    · apply Sym.ext
      simpa using congrArg (fun t : Multiset G => t) hx.symm

/-- At `r = 1` every multiset has a unique sum representation. -/
lemma globallyUniqueMultisets_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) :
    M4Collisions.globallyUniqueMultisets F 1 = F.sym 1 := by
  ext s
  rw [M4Collisions.globallyUniqueMultisets, Finset.mem_filter]
  constructor
  · rintro ⟨hs, -⟩
    exact hs
  · intro hs
    refine ⟨hs, ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨s, ?_⟩
    ext t
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hsum⟩
      apply Sym.ext
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (Sym.card_coe (s := s))
      obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 (Sym.card_coe (s := t))
      rw [ha] at hsum
      rw [hb] at hsum
      simp at hsum
      rw [ha, hb, hsum]
    · rintro rfl
      exact ⟨hs, rfl⟩

/-- Theorem 3: the clean `r = 1` base case. -/
theorem perPrime_factorial_r_eq_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hF : 0 < F.card) :
    (Composition.mF F 1).card = F.card ∧
    M4Core.uniqueWordFraction F 1 = 1 ∧
    M4Collisions.uniqueMultisetTargetFraction F 1 = 1 := by
  have hcard : (F.sym 1).card = F.card := sym_one_card F
  have hpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF
  refine ⟨by rw [mF_one], ?_, ?_⟩
  · change ((M4Collisions.globallyUniqueMultisets F 1).card : ℝ) /
      ((F.sym 1).card : ℝ) = 1
    rw [globallyUniqueMultisets_one, hcard]
    exact div_self hpos.ne'
  · have hsym : (F.sym 1).card = F.card := hcard
    change ((M4Collisions.globallyUniqueMultisets F 1).card : ℝ) /
      ((M1FactorialWords.mSumset F 1).card : ℝ) = 1
    rw [globallyUniqueMultisets_one, mSumset_one, hcard]
    exact div_self hpos.ne'

/-! ## Two-torsion of the short Weierstrass model -/

/-- The `2`-torsion of a short Weierstrass curve over `ZMod p` has at most four
elements, assuming `2` is invertible.  This is `M4Core.card_twoTorsion_le_four`
with the goodness hypothesis replaced by `(2 : ZMod p) ≠ 0`. -/
lemma twoTorsion_card_le_four {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : (2 : ZMod p) ≠ 0) :
    (M1FactorialWords.twoTorsion (M4Core.shortWeierstrassMod p a b).Point).card ≤ 4 := by
  classical
  let W := M4Core.shortWeierstrassMod p a b
  letI : NeZero p := M4Core.factPrimeNeZero p
  letI : NeZero (2 : ZMod p) := ⟨hp2⟩
  let T := M1FactorialWords.twoTorsion W.Point
  have h0 : (0 : W.Point) ∈ T := by
    simp [T, M1FactorialWords.twoTorsion]
  have hne : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro hz
    have hcoeff : (W.twoTorsionPolynomial.toPoly).coeff 3 = 0 := by
      rw [hz]; simp
    have ha : W.twoTorsionPolynomial.a = 4 := by
      simp [WeierstrassCurve.twoTorsionPolynomial]
    have h4 : (W.twoTorsionPolynomial.toPoly).coeff 3 = 4 := by
      rw [Cubic.coeff_eq_a, ha]
    rw [h4] at hcoeff
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have h22 : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h22]
      exact mul_ne_zero hp2 hp2
    exact h4ne hcoeff
  have hdeg : W.twoTorsionPolynomial.toPoly.natDegree ≤ 3 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact Cubic.coeff_eq_zero (by omega)
  have hroots : W.twoTorsionPolynomial.toPoly.roots.toFinset.card ≤ 3 := by
    calc
      W.twoTorsionPolynomial.toPoly.roots.toFinset.card
          ≤ Multiset.card W.twoTorsionPolynomial.toPoly.roots :=
            Multiset.toFinset_card_le _
      _ ≤ W.twoTorsionPolynomial.toPoly.natDegree := Polynomial.card_roots' _
      _ ≤ 3 := hdeg
  let f : W.Point → ZMod p
    | 0 => 0
    | WeierstrassCurve.Affine.Point.some x _ _ => x
  have hf_maps : Set.MapsTo f (T.erase 0)
      (W.twoTorsionPolynomial.toPoly.roots.toFinset : Set (ZMod p)) := by
    intro P hP
    simp only [Finset.mem_coe, Finset.mem_erase, T, M1FactorialWords.twoTorsion,
      Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨hP0, hPtors⟩ := hP
    rcases P with _ | ⟨x, y, hy⟩
    · exact absurd rfl hP0
    · have hsum : WeierstrassCurve.Affine.Point.some x y hy +
          WeierstrassCurve.Affine.Point.some x y hy = 0 := by
        simpa [two_nsmul] using hPtors
      have hroot : W.twoTorsionPolynomial.toPoly.IsRoot x :=
        WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hy hsum
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)
  have hf_inj : Set.InjOn f (T.erase 0 : Set W.Point) := by
    intro P hP Q hQ hfeq
    simp only [Finset.mem_coe, Finset.mem_erase, T, M1FactorialWords.twoTorsion,
      Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    obtain ⟨hP0, hPtors⟩ := hP
    obtain ⟨hQ0, hQtors⟩ := hQ
    rcases P with _ | ⟨x₁, y₁, hy₁⟩
    · exact absurd rfl hP0
    rcases Q with _ | ⟨x₂, y₂, hy₂⟩
    · exact absurd rfl hQ0
    have hx : x₁ = x₂ := hfeq
    have hsumP : WeierstrassCurve.Affine.Point.some x₁ y₁ hy₁ +
        WeierstrassCurve.Affine.Point.some x₁ y₁ hy₁ = 0 := by
      simpa [two_nsmul] using hPtors
    have hsumQ : WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ = 0 := by
      simpa [two_nsmul] using hQtors
    rcases (WeierstrassCurve.Affine.Point.X_eq_iff (W := W)).mp hx with hPQ | hPQ
    · exact hPQ
    · have hQP : WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ =
          -WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ :=
        eq_neg_iff_add_eq_zero.mpr hsumQ
      calc
        WeierstrassCurve.Affine.Point.some x₁ y₁ hy₁ =
            -WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ := hPQ
        _ = WeierstrassCurve.Affine.Point.some x₂ y₂ hy₂ := hQP.symm
  have hcard_erase : (T.erase 0).card ≤ 3 := by
    calc
      (T.erase 0).card
          ≤ (W.twoTorsionPolynomial.toPoly.roots.toFinset).card :=
        Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ ≤ 3 := hroots
  have hcard_eq : T.card = (T.erase 0).card + 1 :=
    (Finset.card_erase_add_one h0).symm
  rw [hcard_eq]
  omega

lemma one_add_pow_le_one_add_two_mul {x : ℝ} {r : ℕ} (hx0 : 0 ≤ x)
    (hrx : (r : ℝ) * x ≤ 1) :
    (1 + x) ^ r ≤ 1 + 2 * (r : ℝ) * x := by
  have hbase : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpow : (1 + x) ^ r ≤ (Real.exp x) ^ r :=
    pow_le_pow_left₀ (by linarith) hbase r
  have hpow' : (Real.exp x) ^ r = Real.exp ((r : ℝ) * x) := by
    rw [← Real.exp_nat_mul]
  have hy0 : 0 ≤ (r : ℝ) * x := mul_nonneg (Nat.cast_nonneg r) hx0
  have hexp : Real.exp ((r : ℝ) * x) ≤ 1 + 2 * ((r : ℝ) * x) := by
    have h := Real.abs_exp_sub_one_le (x := (r : ℝ) * x)
      (by rwa [abs_of_nonneg hy0])
    have hle : Real.exp ((r : ℝ) * x) - 1 ≤ 2 * ((r : ℝ) * x) := by
      have h' := le_trans (le_abs_self _) h
      rwa [abs_of_nonneg hy0] at h'
    linarith
  calc
    (1 + x) ^ r ≤ (Real.exp x) ^ r := hpow
    _ = Real.exp ((r : ℝ) * x) := hpow'
    _ ≤ 1 + 2 * ((r : ℝ) * x) := hexp
    _ = 1 + 2 * (r : ℝ) * x := by ring

lemma sym_lower (f r : ℕ) (hr : 1 ≤ r) :
    (f : ℝ) ^ r / (Nat.factorial r : ℝ) ≤
      (Nat.choose (f + r - 1) r : ℝ) := by
  have hdesc : (f + r - 1).descFactorial r =
      (Nat.factorial r) * (Nat.choose (f + r - 1) r) :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have hpow : f ^ r ≤ (f + r - 1).descFactorial r := by
    have h := Nat.pow_sub_le_descFactorial (f + r - 1) r
    have hfr : f + r - 1 + 1 - r = f := by omega
    rwa [hfr] at h
  have hcast : (f : ℝ) ^ r ≤
      (Nat.factorial r : ℝ) * (Nat.choose (f + r - 1) r : ℝ) := by
    have hnat : f ^ r ≤ (Nat.factorial r) * (Nat.choose (f + r - 1) r) := by
      rwa [hdesc] at hpow
    have hcastNat : ((f ^ r : ℕ) : ℝ) ≤
        ((Nat.factorial r * Nat.choose (f + r - 1) r : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcastNat
    simpa using hcastNat
  have hR : (0 : ℝ) < (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.factorial_pos r
  rw [div_le_iff₀ hR]
  simpa [mul_comm] using hcast

lemma sym_upper (f r : ℕ) (hr : 1 ≤ r) (hf : 0 < f)
    (hrx : (r : ℝ) * ((r : ℝ) / (f : ℝ)) ≤ 1) :
    (Nat.choose (f + r - 1) r : ℝ) ≤
      (1 + 2 * ((r : ℝ) ^ 2 / (f : ℝ))) *
        ((f : ℝ) ^ r / (Nat.factorial r : ℝ)) := by
  have hfR : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hR : (0 : ℝ) < (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.factorial_pos r
  have hchoose : (Nat.choose (f + r - 1) r : ℝ) ≤
      ((f + r - 1 : ℕ) : ℝ) ^ r / (Nat.factorial r : ℝ) :=
    Nat.choose_le_pow_div r (f + r - 1)
  have hbase : ((f + r - 1 : ℕ) : ℝ) ≤ ((f + r : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (f + r) 1
  have hpow : ((f + r - 1 : ℕ) : ℝ) ^ r ≤ ((f + r : ℕ) : ℝ) ^ r :=
    pow_le_pow_left₀ (by positivity) hbase r
  have hsplit : ((f + r : ℕ) : ℝ) = (f : ℝ) * (1 + (r : ℝ) / (f : ℝ)) := by
    push_cast
    field_simp [hfR.ne']
  have hpow_exp : (1 + (r : ℝ) / (f : ℝ)) ^ r ≤
      1 + 2 * (r : ℝ) * ((r : ℝ) / (f : ℝ)) :=
    one_add_pow_le_one_add_two_mul (by positivity) hrx
  have hmul : ((f + r : ℕ) : ℝ) ^ r ≤
      (f : ℝ) ^ r * (1 + 2 * ((r : ℝ) ^ 2 / (f : ℝ))) := by
    rw [hsplit, mul_pow]
    have hnon : (0 : ℝ) ≤ (f : ℝ) ^ r := by positivity
    calc
      (f : ℝ) ^ r * (1 + (r : ℝ) / (f : ℝ)) ^ r
          ≤ (f : ℝ) ^ r *
              (1 + 2 * (r : ℝ) * ((r : ℝ) / (f : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_exp hnon
      _ = (f : ℝ) ^ r * (1 + 2 * ((r : ℝ) ^ 2 / (f : ℝ))) := by
        congr 1
        field_simp [hfR.ne']
  calc
    (Nat.choose (f + r - 1) r : ℝ)
        ≤ ((f + r - 1 : ℕ) : ℝ) ^ r / (Nat.factorial r : ℝ) := hchoose
    _ ≤ ((f + r : ℕ) : ℝ) ^ r / (Nat.factorial r : ℝ) := by
      gcongr
    _ ≤ ((f : ℝ) ^ r * (1 + 2 * ((r : ℝ) ^ 2 / (f : ℝ)))) /
          (Nat.factorial r : ℝ) := by
      gcongr
    _ = (1 + 2 * ((r : ℝ) ^ 2 / (f : ℝ))) *
          ((f : ℝ) ^ r / (Nat.factorial r : ℝ)) := by ring

lemma sym_card_noFintype {G : Type*} [DecidableEq G] (F : Finset G) (m : ℕ) :
    (F.sym m).card = Nat.choose (F.card + m - 1) m := by
  classical
  let e : Sym ↥F m → Sym G m := fun s => Sym.map Subtype.val s
  have he : Function.Injective e := fun a b hab =>
    Sym.map_injective Subtype.val_injective m hab
  have himage : (Finset.univ : Finset (Sym ↥F m)).image e = F.sym m := by
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t, -, rfl⟩
      rw [Finset.mem_sym_iff]
      intro a ha
      rw [Sym.mem_map] at ha
      obtain ⟨b, -, rfl⟩ := ha
      exact b.2
    · intro hs
      refine ⟨Sym.map (fun x : {a // a ∈ s} => ⟨x.1, ?_⟩) s.attach, mem_univ _, ?_⟩
      · exact (Finset.mem_sym_iff.1 hs) x.1 x.2
      · change Sym.map Subtype.val
          (Sym.map (fun x : {a // a ∈ s} => ⟨x.1, (Finset.mem_sym_iff.1 hs) x.1 x.2⟩)
            s.attach) = s
        rw [Sym.map_map]
        simpa using Sym.attach_map_coe s
  rw [← himage, Finset.card_image_of_injective _ he, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_coe]

lemma alg_facts
    (f r R N C : ℕ) (ε g a0 : ℝ)
    (hr2 : 2 ≤ r) (hf : 0 < f) (hε0 : 0 < ε) (hε1 : ε ≤ 1/4)
    (hRdef : R = Nat.factorial r)
    (hg_def : g = (f:ℝ)^r / (R:ℝ))
    (hNdef : N = f^r - r*r*f^(r-1))
    (ha0_def : a0 = (N:ℝ)/(R:ℝ))
    (hle_num : r*r*f^(r-1) ≤ f^r)
    (hSym : (r:ℝ)^2/(f:ℝ) ≤ ε/8)
    (hC_lower : (N:ℝ) ≤ (C:ℝ)*(R:ℝ)) :
    (N:ℝ) = (f:ℝ)^r - (r:ℝ)^2*(f:ℝ)^(r-1) ∧
    a0 = (1 - (r:ℝ)^2/(f:ℝ)) * g ∧
    (N / R) = Nat.floor a0 ∧
    a0 ≤ (C:ℝ) ∧
    4 ≤ g * ε^2 := by
  have hfR : (0:ℝ) < (f:ℝ) := by exact_mod_cast hf
  have hRpos : (0:ℝ) < (R:ℝ) := by
    rw [hRdef]; exact_mod_cast Nat.factorial_pos r
  have hpowf : (f:ℝ) * (f:ℝ)^(r-1) = (f:ℝ)^r := by
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  have hNcast : (N:ℝ) = (f:ℝ)^r - (r:ℝ)^2*(f:ℝ)^(r-1) := by
    rw [hNdef, Nat.cast_sub hle_num]
    push_cast
    ring
  have ha0_g : a0 = (1 - (r:ℝ)^2/(f:ℝ)) * g := by
    rw [ha0_def, hNcast, hg_def]
    field_simp [hfR.ne', hRpos.ne']
    rw [sub_mul]
    have hpowf' : (f:ℝ)^(r-1) * (f:ℝ) = (f:ℝ)^r := by
      rw [mul_comm, hpowf]
    rw [mul_assoc, hpowf']
    ring
  have hA0n_eq : (N / R) = Nat.floor a0 := by
    rw [ha0_def, Nat.floor_div_eq_div]
  have hC_ge : a0 ≤ (C:ℝ) := by
    rw [ha0_def, div_le_iff₀ hRpos]
    rw [hNcast]
    linarith [hC_lower]
  have hrR : (0:ℝ) < (r:ℝ) := by
    have : (0:ℝ) < (2:ℝ) := by norm_num
    exact lt_of_lt_of_le this (by exact_mod_cast hr2)
  have hfr_ge : 8*(r:ℝ)^2/ε ≤ (f:ℝ) := by
    have h1 : (r:ℝ)^2 ≤ (ε/8)*(f:ℝ) := (div_le_iff₀ hfR).mp hSym
    rw [div_le_iff₀ hε0]
    nlinarith
  have hbase : 8*(r:ℝ)/ε ≤ (f:ℝ)/(r:ℝ) := by
    rw [le_div_iff₀ hrR]
    calc 8*(r:ℝ)/ε * (r:ℝ) = 8*(r:ℝ)^2/ε := by field_simp
      _ ≤ (f:ℝ) := hfr_ge
  have hbase_nonneg : 0 ≤ 8*(r:ℝ)/ε := by positivity
  have hR_le : (R:ℝ) ≤ (r:ℝ)^r := by
    rw [hRdef]
    exact_mod_cast Nat.factorial_le_pow r
  have hg_ge_ratio : ((f:ℝ)/(r:ℝ))^r ≤ g := by
    rw [hg_def, div_pow]
    have hnum : 0 ≤ (f:ℝ)^r := by positivity
    have hden : 0 < (r:ℝ)^r := by positivity
    have hfac : 0 < (R:ℝ) := hRpos
    rw [div_le_div_iff₀ hden hfac]
    exact mul_le_mul_of_nonneg_left hR_le hnum
  have hbig_ratio : ((8*(r:ℝ)/ε)^r) ≤ g :=
    le_trans (pow_le_pow_left₀ hbase_nonneg hbase r) hg_ge_ratio
  have hbase2 : (16:ℝ)/ε ≤ 8*(r:ℝ)/ε := by
    have hr2R : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr2
    have h16 : (16:ℝ) ≤ 8*(r:ℝ) := by nlinarith
    exact div_le_div_of_nonneg_right h16 hε0.le
  have hbase2_nonneg : 0 ≤ (16:ℝ)/ε := by positivity
  have hge1 : (1:ℝ) ≤ (16:ℝ)/ε := by
    rw [le_div_iff₀ hε0]
    nlinarith [hε1]
  have hpow2 : ((16:ℝ)/ε)^2 ≤ ((16:ℝ)/ε)^r :=
    pow_le_pow_right₀ hge1 hr2
  have hbig2 : (4:ℝ)/ε^2 ≤ g := by
    calc
      (4:ℝ)/ε^2 ≤ (256:ℝ)/ε^2 := by gcongr; norm_num
      _ = ((16:ℝ)/ε)^2 := by field_simp; ring
      _ ≤ ((16:ℝ)/ε)^r := hpow2
      _ ≤ ((8*(r:ℝ)/ε))^r := pow_le_pow_left₀ hbase2_nonneg hbase2 r
      _ ≤ g := hbig_ratio
  have hε2pos : 0 < ε^2 := by positivity
  have hbig : 4 ≤ g * ε^2 := by
    have := (div_le_iff₀ hε2pos).mp hbig2
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  exact ⟨hNcast, ha0_g, hA0n_eq, hC_ge, hbig⟩

lemma arith_test
    (f r R S C A0n Bn L : ℕ) (ε g a0 : ℝ)
    (hf : 0 < f) (hR : 0 < R)
    (hg_def : g = (f:ℝ)^r / (R:ℝ))
    (ha0_g : a0 = (1 - (r:ℝ)^2/(f:ℝ)) * g)
    (hA0n_eq : A0n = Nat.floor a0)
    (hC_ge : a0 ≤ (C:ℝ))
    (hC_le_S : C ≤ S)
    (hB_upper : (Bn:ℝ) ≤ (ε/4)*g)
    (hS_upper : (S:ℝ) ≤ (1+ε/4)*g)
    (hg_big : 4 ≤ g * ε^2)
    (hSym : (r:ℝ)^2/(f:ℝ) ≤ ε/8)
    (hε1 : ε ≤ 1/4)
    (hL_eq : L = A0n - Bn)
    :
    (1-ε)*(S:ℝ) ≤ ((L - (S-C) : ℕ):ℝ) := by
  have hA0_ge : a0 - 1 ≤ (A0n:ℝ) := by
    have h := Nat.lt_floor_add_one a0
    rw [← hA0n_eq] at h
    linarith
  have hL_ge : a0 - 1 - (Bn:ℝ) ≤ (L:ℝ) := by
    rw [hL_eq]
    by_cases hble : Bn ≤ A0n
    · rw [Nat.cast_sub hble]
      linarith
    · have hzero : A0n - Bn = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hble))
      rw [hzero]
      push_cast
      have hbleR : (A0n:ℝ) < (Bn:ℝ) := by exact_mod_cast not_le.mp hble
      linarith [hA0_ge, hbleR]
  have hg_nonneg : 0 ≤ g := by
    rw [hg_def]
    positivity
  have hρg : ((r:ℝ)^2/(f:ℝ))*g ≤ (ε/8)*g :=
    mul_le_mul_of_nonneg_right hSym hg_nonneg
  have hε2 : 1 ≤ g * (ε^2/4) := by nlinarith [hg_big]
  have hslack : (2-ε)*(S:ℝ) + 1 ≤ 2*a0 - (Bn:ℝ) := by
    nlinarith [hS_upper, hB_upper, ha0_g, hρg, hε2, hε1, hε2]
  have hS_nonneg : (0:ℝ) ≤ (S:ℝ) := by positivity
  have hS_real_le : (S:ℝ) ≤ (L:ℝ)+(C:ℝ) := by
    nlinarith [hL_ge, hC_ge, hslack, hε1, hS_nonneg]
  have hnat_le : S ≤ L + C := by exact_mod_cast hS_real_le
  have hLN_nat : L - (S - C) = L + C - S := by omega
  have hLN_cast : ((L - (S - C) : ℕ):ℝ) = (L:ℝ)+(C:ℝ)-(S:ℝ) := by
    rw [hLN_nat, Nat.cast_sub hnat_le]
    push_cast
    ring
  rw [hLN_cast]
  linarith [hL_ge, hC_ge, hslack]

noncomputable abbrev perPrimeF (A B : ℤ) (p X : ℕ) [Fact p.Prime] :
    Finset (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point :=
  M4Core.dilatedIntervalPoints A B p 1 X

theorem perPrime_factorial_bounds_of_estimates
    (p : ℕ) [Fact p.Prime] (A B : ℤ) (X r : ℕ) (hXp : X < p) (hr : 1 ≤ r)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hF_ge : (1 / 2 : ℝ) * (X : ℝ) ≤ ((perPrimeF A B p X).card : ℝ))
    (hF_le : ((perPrimeF A B p X).card : ℝ) ≤ 2 * (X : ℝ))
    (hF_card_ge : 4 ≤ (perPrimeF A B p X).card)
    (hSym_ratio : ((r : ℝ) ^ 2) / ((perPrimeF A B p X).card : ℝ) ≤ ε / 8)
    (hr_le : r ≤ (perPrimeF A B p X).card / 4)
    (hTor : ((r : ℝ) * (2 : ℝ) ^ r * 4 * (Nat.factorial r : ℝ)) /
        ((perPrimeF A B p X).card : ℝ) ≤ ε / 8)
    (hOdd : ((M1CleanTransfer.oddMultZeroSumTuples (perPrimeF A B p X)
        (M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := X)) r).card : ℝ) /
        (((perPrimeF A B p X).card : ℝ) ^ r * (Nat.factorial r : ℝ)) ≤ ε / 8) :
    |(((Composition.mF (perPrimeF A B p X) r).card : ℝ) /
        (((perPrimeF A B p X).card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ ε ∧
    1 - ε ≤ M4Core.uniqueWordFraction (perPrimeF A B p X) r ∧
    1 - ε ≤ M4Collisions.uniqueMultisetTargetFraction (perPrimeF A B p X) r := by
  classical
  rcases Nat.lt_or_eq_of_le hr with hr_lt | rfl
  · have hr2 : 2 ≤ r := by omega
    set F : Finset (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point :=
      perPrimeF A B p X with hFdef
    set xCoord : (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point → ℤ :=
      M4Energy.pointX (A := A) (B := B) (p := p) (u := 1) (X := X) with hxdef
    let f : ℕ := F.card
    let R : ℕ := Nat.factorial r
    let S : ℕ := (F.sym r).card
    let C : ℕ := (M1FactorialWords.cleanWords F xCoord r).card
    let T : ℕ := (M1FactorialWords.twoTorsion
      (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point).card
    let O : ℕ := (M1CleanTransfer.oddMultZeroSumTuples F xCoord r).card
    let Nnum : ℕ := f^r - r*r*f^(r-1)
    let Nnc : ℕ := M4Collisions.nonCleanMultisetCount F xCoord r
    let A0n : ℕ := Nnum / R
    let Bn : ℕ := r * 2^r * T * f^(r-1) + O / (R * R)
    let L : ℕ := M4Collisions.explicitCleanCount F xCoord r
    let g : ℝ := (f:ℝ)^r / (R:ℝ)
    let a0 : ℝ := (Nnum:ℝ)/(R:ℝ)
    have hF_ge' : (1/2:ℝ)*(X:ℝ) ≤ (f:ℝ) := by
      dsimp [f]
      rw [hFdef]
      exact hF_ge
    have hF_le' : (f:ℝ) ≤ 2*(X:ℝ) := by
      dsimp [f]
      rw [hFdef]
      exact hF_le
    have hF_card_ge' : 4 ≤ f := by
      dsimp [f]
      rw [hFdef]
      exact hF_card_ge
    have hFpos : 0 < f := by omega
    have hSym' : ((r:ℝ)^2)/(f:ℝ) ≤ ε/8 := by
      dsimp [f]
      rw [hFdef]
      simpa only [perPrimeF] using hSym_ratio
    have hr_le' : r ≤ f / 4 := by
      dsimp [f]
      rw [hFdef]
      exact hr_le
    have hTor' : ((r:ℝ)*(2:ℝ)^r*4*(R:ℝ))/(f:ℝ) ≤ ε/8 := by
      dsimp [f, R]
      rw [hFdef]
      simpa only [perPrimeF] using hTor
    have hOdd' : (O:ℝ)/((f:ℝ)^r*(R:ℝ)) ≤ ε/8 := by
      dsimp [O, f, R]
      rw [hFdef, hxdef]
      simpa only [perPrimeF] using hOdd
    have hF_sym : ∀ P ∈ F, -P ∈ F := by
      intro P hP
      rw [hFdef] at hP ⊢
      simpa [perPrimeF, M4Core.dilatedIntervalPoints, Int.cast_one, one_pow] using
        M4Core.intervalPoints_sym p (A * (1:ℤ)^4) (B * (1:ℤ)^6) X hP
    have hx_neg : ∀ P, xCoord (-P) = xCoord P := by
      intro P
      rw [hxdef]
      exact M4Energy.pointX_neg (A := A) (B := B) (p := p) (u := 1) (X := X) hXp P
    have hx_fiber : ∀ a : ℤ, (F.filter (fun P => xCoord P = a)).card ≤ 2 := by
      intro a
      rw [hFdef, hxdef]
      simpa [perPrimeF, M4Core.dilatedIntervalPoints, Int.cast_one, one_pow] using
        M4Energy.pointX_fiber_card_le_two (A := A) (B := B) (p := p) (u := 1) (X := X) a
    obtain ⟨hfracWord, hfracTgt⟩ :=
      M4Collisions.unique_word_and_target_counts_ge F xCoord r hF_sym hx_neg hx_fiber hr
    have hclean := M1CleanTransfer.cleanWords_mul_factorial_lower_bound
      (F := F) (xCoord := xCoord) (r := r) hx_fiber
    have hC_lower : (Nnum:ℝ) ≤ (C:ℝ)*(R:ℝ) := by
      dsimp [Nnum, C, R]
      exact_mod_cast hclean
    have hfR : (0:ℝ) < (f:ℝ) := by exact_mod_cast hFpos
    have hr2_le_f : r*r ≤ f := by
      have hratio : ((r:ℝ)^2)/(f:ℝ) ≤ 1 := by
        have : ε/8 ≤ 1/8 := by nlinarith [hε1]
        linarith [hSym']
      have : (r:ℝ)^2 ≤ (f:ℝ) := by
        have := (div_le_iff₀ hfR).mp hratio
        nlinarith
      have hnat : r^2 ≤ f := by exact_mod_cast this
      simpa [pow_two] using hnat
    have hle_num : r*r*f^(r-1) ≤ f^r := by
      have hpow : f * f^(r-1) = f^r := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      calc
        r*r*f^(r-1) = (r*r)*f^(r-1) := rfl
        _ ≤ f*f^(r-1) := Nat.mul_le_mul_right _ hr2_le_f
        _ = f^r := hpow
    obtain ⟨hNcast, ha0_g, hA0n_eq, hC_ge, hg_big⟩ :=
      alg_facts f r R Nnum C ε g a0 hr2 hFpos hε0 hε1 rfl rfl rfl rfl
        hle_num hSym' hC_lower
    have hX2 : 2 ≤ X := by
      have h4 : (4:ℝ) ≤ (f:ℝ) := by exact_mod_cast hF_card_ge'
      have : (4:ℝ) ≤ 2*(X:ℝ) := le_trans h4 hF_le'
      have : (2:ℝ) ≤ (X:ℝ) := by nlinarith
      exact_mod_cast this
    have hp2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hp_gt_two : 2 < p := lt_of_le_of_lt hX2 hXp
      omega
    have hT4 : T ≤ 4 := by
      dsimp [T]
      exact twoTorsion_card_le_four (a := A * (1:ℤ)^4) (b := B * (1:ℤ)^6) hp2
    have hgpos : 0 < g := by dsimp [g]; positivity
    have hgnonneg : 0 ≤ g := le_of_lt hgpos
    have hpowf : (f:ℝ) * (f:ℝ)^(r-1) = (f:ℝ)^r := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hfpow_g : (f:ℝ)^(r-1) = (R:ℝ)/(f:ℝ) * g := by
      dsimp [g]
      field_simp [hfR.ne']
      rw [mul_div_cancel_left₀ ((f:ℝ)^r) (by positivity : (R:ℝ) ≠ 0)]
      simpa [mul_comm] using hpowf
    have hterm1 : ((r * 2 ^ r * T * f ^ (r - 1) : ℕ) : ℝ) ≤ (ε / 8) * g := by
      have hcast : ((r * 2 ^ r * T * f ^ (r - 1) : ℕ) : ℝ) =
          (r:ℝ)*(2:ℝ)^r*(T:ℝ)*((f:ℝ)^(r-1)) := by push_cast; ring
      rw [hcast]
      set Acoef : ℝ := (r:ℝ)*(2:ℝ)^r*((R:ℝ)/(f:ℝ)) with hAcoef
      have hA_nonneg : 0 ≤ Acoef := by dsimp [Acoef]; positivity
      have hT4R : (T:ℝ) ≤ 4 := by exact_mod_cast hT4
      have h1 : Acoef * (T:ℝ) ≤ Acoef * 4 :=
        mul_le_mul_of_nonneg_left hT4R hA_nonneg
      have h2 : Acoef * (T:ℝ) * g ≤ Acoef * 4 * g :=
        mul_le_mul_of_nonneg_right h1 hgnonneg
      have hTor'' : Acoef * 4 ≤ ε/8 := by
        dsimp [Acoef]
        have h := hTor'
        field_simp [hfR.ne'] at h ⊢
        linarith
      have h3 : Acoef * 4 * g ≤ (ε/8)*g :=
        mul_le_mul_of_nonneg_right hTor'' hgnonneg
      calc
        (r:ℝ)*(2:ℝ)^r*(T:ℝ)*((f:ℝ)^(r-1)) = Acoef*(T:ℝ)*g := by
          rw [hfpow_g]; dsimp [Acoef]; ring
        _ ≤ Acoef*4*g := h2
        _ ≤ (ε/8)*g := h3
    have hterm2 : ((O / (R * R) : ℕ) : ℝ) ≤ (ε / 8) * g := by
      have hdiv : ((O / (R*R) : ℕ) : ℝ) ≤ (O:ℝ)/((R:ℝ)*(R:ℝ)) := by
        have := Nat.cast_div_le (α := ℝ) (m := O) (n := R*R)
        simpa [Nat.cast_mul] using this
      have hfr_ne : (f:ℝ)^r ≠ 0 := by positivity
      have hRne : (R:ℝ) ≠ 0 := by positivity
      have hO_g : (O:ℝ)/((R:ℝ)*(R:ℝ)) =
          ((O:ℝ)/(((f:ℝ)^r)*(R:ℝ))) * g := by
        dsimp [g]
        field_simp [hfr_ne, hRne]
      calc
        ((O / (R * R) : ℕ) : ℝ) ≤ (O:ℝ)/((R:ℝ)*(R:ℝ)) := hdiv
        _ = ((O:ℝ)/(((f:ℝ)^r)*(R:ℝ))) * g := hO_g
        _ ≤ (ε/8)*g := mul_le_mul_of_nonneg_right hOdd' hgnonneg
    have hB_upper : (Bn:ℝ) ≤ (ε/4)*g := by
      dsimp [Bn]
      push_cast
      have hterm1' := hterm1
      push_cast at hterm1'
      linarith [hterm1', hterm2]
    have hC_le_S : C ≤ S := by
      have hsub : M4Collisions.cleanSym F xCoord r ⊆ F.sym r := by
        intro s hs
        rw [M4Collisions.mem_cleanSym_iff] at hs
        obtain ⟨W, hW, rfl⟩ := hs
        exact M4Collisions.cleanSymOf_mem_sym hW
      dsimp only [C, S]
      rw [← M4Collisions.cleanSym_card]
      exact Finset.card_le_card hsub
    have hS_eq : S = Nat.choose (f + r - 1) r := by
      dsimp [S, f]
      exact sym_card_noFintype F r
    have hS_lower : g ≤ (S:ℝ) := by
      rw [hS_eq]
      simpa [g, R] using sym_lower f r hr
    have hS_upper : (S:ℝ) ≤ (1+ε/4)*g := by
      rw [hS_eq]
      have hrx : (r:ℝ)*((r:ℝ)/(f:ℝ)) ≤ 1 := by
        have hratio : ((r:ℝ)^2)/(f:ℝ) ≤ 1/4 := by
          have : ε/8 ≤ 1/32 := by nlinarith [hε1]
          linarith [hSym']
        have h2 : (r:ℝ)*((r:ℝ)/(f:ℝ)) = ((r:ℝ)^2)/(f:ℝ) := by ring
        rw [h2]; linarith
      have hupper := sym_upper f r hr hFpos hrx
      have hcoef : 1 + 2*((r:ℝ)^2/(f:ℝ)) ≤ 1 + ε/4 := by
        have : 2*((r:ℝ)^2/(f:ℝ)) ≤ ε/4 := by linarith [hSym']
        linarith
      have hupper' : (Nat.choose (f + r - 1) r : ℝ) ≤
          (1 + 2*((r:ℝ)^2/(f:ℝ))) * g := by
        simpa [g, R] using hupper
      exact le_trans hupper' (mul_le_mul_of_nonneg_right hcoef hgnonneg)
    have hL_eq : L = A0n - Bn := by
      dsimp [L, A0n, Bn, Nnum, T, O, R, f, M4Collisions.explicitCleanCount]
    have hLN_nc : (1-ε)*(S:ℝ) ≤ ((L - Nnc : ℕ):ℝ) := by
      have h := arith_test f r R S C A0n Bn L ε g a0 hFpos
        (by dsimp [R]; exact_mod_cast Nat.factorial_pos r) rfl ha0_g hA0n_eq
        hC_ge hC_le_S hB_upper hS_upper hg_big hSym' hε1 hL_eq
      simpa [Nnc, M4Collisions.nonCleanMultisetCount, S, C] using h
    have hU_ms : L ≤ (M1FactorialWords.mSumset F r).card := by
      have h := (M1CleanTransfer.uniqueCleanWords_mSumset_card_lower_bound_explicit
        (F := F) (xCoord := xCoord) (r := r) hF_sym hx_neg hx_fiber hr).2
      simpa [L, A0n, Bn, Nnum, T, O, R, f, M4Collisions.explicitCleanCount] using h
    have hmF_eq : (Composition.mF F r).card = (M1FactorialWords.mSumset F r).card :=
      mF_card_eq_mSumset_card F r
    have hmF_le_S : (Composition.mF F r).card ≤ S := by
      rw [hmF_eq]
      exact Finset.card_image_le
    have hms_le_S : (M1FactorialWords.mSumset F r).card ≤ S := Finset.card_image_le
    have hLmN_le : L - Nnc ≤ (M1FactorialWords.mSumset F r).card :=
      le_trans (Nat.sub_le _ _) hU_ms
    have hmF_ge : (1-ε)*g ≤ ((Composition.mF F r).card:ℝ) := by
      have h1 : (1-ε)*g ≤ (1-ε)*(S:ℝ) :=
        mul_le_mul_of_nonneg_left hS_lower (by linarith [hε1])
      have h3 : ((L - Nnc : ℕ):ℝ) ≤ ((Composition.mF F r).card:ℝ) := by
        rw [hmF_eq]
        exact_mod_cast hLmN_le
      exact le_trans h1 (le_trans hLN_nc h3)
    have hmF_le_1eps : ((Composition.mF F r).card:ℝ) ≤ (1+ε/4)*g := by
      have : ((Composition.mF F r).card:ℝ) ≤ (S:ℝ) := by exact_mod_cast hmF_le_S
      exact le_trans this hS_upper
    have hmissing : F.Nonempty := Finset.card_pos.1 (by omega : 0 < F.card)
    obtain ⟨a, ha⟩ := hmissing
    have hms_pos : 0 < (M1FactorialWords.mSumset F r).card := by
      apply Finset.card_pos.2
      let s : Sym (M4Core.shortWeierstrassMod p (A * (1:ℤ)^4) (B * (1:ℤ)^6)).Point r :=
        ⟨Multiset.replicate r a, by simp⟩
      refine ⟨r • a, ?_⟩
      rw [M1FactorialWords.mem_mSumset]
      refine ⟨s, ?_, ?_⟩
      · rw [Finset.mem_sym_iff]
        intro x hx
        have hx' : x = a := by
          simpa [s] using (Multiset.mem_replicate.1 hx).2
        simpa [hx'] using ha
      · simp [s]
    have hms_posR : (0:ℝ) < ((M1FactorialWords.mSumset F r).card:ℝ) := by
      exact_mod_cast hms_pos
    have hfracTgt' : ((L - Nnc : ℕ):ℝ) /
        ((M1FactorialWords.mSumset F r).card:ℝ) ≤
        M4Collisions.uniqueMultisetTargetFraction F r := by
      simpa [L, Nnc, M4Collisions.explicitCleanCount,
        M4Collisions.nonCleanMultisetCount] using hfracTgt
    have htarget_lower : 1-ε ≤ M4Collisions.uniqueMultisetTargetFraction F r := by
      have hdiv : (1-ε) ≤ ((L - Nnc : ℕ):ℝ) /
          ((M1FactorialWords.mSumset F r).card:ℝ) := by
        rw [le_div_iff₀ hms_posR]
        have hmsS : ((M1FactorialWords.mSumset F r).card:ℝ) ≤ (S:ℝ) := by
          exact_mod_cast hms_le_S
        have : (1-ε)*((M1FactorialWords.mSumset F r).card:ℝ) ≤ (1-ε)*(S:ℝ) :=
          mul_le_mul_of_nonneg_left hmsS (by linarith [hε1])
        linarith [hLN_nc, this]
      exact le_trans hdiv hfracTgt'
    have hword_lower : 1-ε ≤ M4Core.uniqueWordFraction F r := by
      have h1 : (1-ε)*g ≤ (1-ε)*(S:ℝ) :=
        mul_le_mul_of_nonneg_left hS_lower (by linarith [hε1])
      have h2 : (1-ε)*(S:ℝ) ≤ ((L - Nnc : ℕ):ℝ) := hLN_nc
      have h3 : ((L - Nnc : ℕ):ℝ) / (S:ℝ) ≤ M4Core.uniqueWordFraction F r := by
        simpa [L, Nnc, M4Collisions.explicitCleanCount,
          M4Collisions.nonCleanMultisetCount] using hfracWord
      have h4 : (1-ε) ≤ ((L - Nnc : ℕ):ℝ)/(S:ℝ) := by
        by_cases hS0 : S = 0
        · have hS0' : (S:ℝ) = 0 := by exact_mod_cast hS0
          have hg0 : g ≤ 0 := by simpa [hS0'] using hS_lower
          linarith [hgpos, hg0]
        · have hSpos : (0:ℝ) < (S:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
          rw [le_div_iff₀ hSpos]
          linarith [h1, h2]
      exact le_trans h4 h3
    have habs : |((Composition.mF F r).card:ℝ)/g - 1| ≤ ε := by
      rw [abs_le]
      constructor
      · have : 1-ε ≤ ((Composition.mF F r).card:ℝ)/g := by
          rw [le_div_iff₀ hgpos]
          exact hmF_ge
        linarith
      · have : ((Composition.mF F r).card:ℝ)/g ≤ 1+ε/4 := by
          rw [div_le_iff₀ hgpos]
          exact hmF_le_1eps
        linarith [hε0, hε1]
    refine ⟨?_, ?_, ?_⟩
    · simpa [g, f, R] using habs
    · simpa [F] using hword_lower
    · simpa [F] using htarget_lower
  · have hFpos : 0 < (perPrimeF A B p X).card := by omega
    obtain ⟨hmF, huW, huM⟩ := perPrime_factorial_r_eq_one (perPrimeF A B p X) hFpos
    refine ⟨?_, ?_, ?_⟩
    · rw [hmF]
      have hfac1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
      rw [pow_one, hfac1, div_one]
      rw [div_self (by positivity : ((perPrimeF A B p X).card : ℝ) ≠ 0)]
      norm_num
      linarith [hε0]
    · rw [huW]; linarith [hε1]
    · rw [huM]; linarith [hε1]

end EllipticCoverage.M4Capstone
