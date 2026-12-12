-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section

/-!
# Gauss-sum modulus and elementary period cancellation

This file contains the Mathlib-only core of the Polya--Vinogradov argument for
primitive quadratic Dirichlet characters over `ZMod N`.

The main analytic identities are:

* `dft_dft_eq_gauss_mul` : the Fourier transform of the Fourier transform of
  a primitive quadratic character is the Gauss sum times a character sum.
* `dirichletGaussSum_sq` : `tau(chi)^2 = chi(-1) * N`.
* `dirichletGaussSum_norm_sq` : `||tau(chi)||^2 = N`.
* `char_eq_gaussSum_mul_sum` : the Fourier expansion of `chi`.
* `intervalSum_norm_le` : the elementary interval bound `||sum_{v=1}^H chi(v)|| <= N`.

These are the ingredients needed for the Polya--Vinogradov bound.  The remaining
harmonic-sum estimate is completed in `EllipticCoverage.M2PVClose.HarmonicPV`.
-/

open Finset ZMod DirichletCharacter

namespace EllipticCoverage.M2PolyaVinogradov

variable {N : ℕ} [NeZero N]

/-- A primitive character of level `N > 1` is not the principal character. -/
lemma IsPrimitive.ne_one {χ : DirichletCharacter ℂ N} (hN : 1 < N)
    (hχ : IsPrimitive χ) : χ ≠ 1 := by
  intro h1
  rw [isPrimitive_def, h1, conductor_one] at hχ
  omega

/-- The discrete Fourier transform of the Fourier transform of a primitive
quadratic character, expressed in terms of its Gauss sum. -/
lemma dft_dft_eq_gauss_mul {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (hχ2 : χ.IsQuadratic) (j : ZMod N) :
    𝓕 (𝓕 χ) j = gaussSum χ stdAddChar *
      ∑ a : ZMod N, χ a * stdAddChar (a * j) := by
  rw [dft_apply]
  simp only [hχ.fourierTransform_eq_inv_mul_gaussSum, hχ2.inv, smul_eq_mul]
  calc (∑ a : ZMod N, stdAddChar (-(a * j)) * (χ (-a) * gaussSum χ stdAddChar))
      = gaussSum χ stdAddChar *
          ∑ a : ZMod N, stdAddChar (-(a * j)) * χ (-a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = gaussSum χ stdAddChar *
          ∑ a : ZMod N, stdAddChar (a * j) * χ a := by
        congr 1
        exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun a => by simp)
    _ = gaussSum χ stdAddChar * ∑ a : ZMod N, χ a * stdAddChar (a * j) := by
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        ring

/-- For a primitive quadratic Dirichlet character, `tau(chi)^2 = chi(-1) * N`. -/
theorem dirichletGaussSum_sq {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (hχ2 : χ.IsQuadratic) :
    gaussSum χ stdAddChar ^ 2 = χ (-1) * (N : ℂ) := by
  have hcalc := dft_dft_eq_gauss_mul hχ hχ2 (-1)
  have hdft : 𝓕 (𝓕 χ) (-1) = (N : ℂ) := by
    have := congr_fun (dft_dft χ) (-1)
    simpa [smul_eq_mul] using this
  have hS : (∑ a : ZMod N, χ a * stdAddChar (a * (-1)))
      = χ (-1) * gaussSum χ stdAddChar := by
    rw [show (∑ a : ZMod N, χ a * stdAddChar (a * (-1)))
        = ∑ a : ZMod N, χ (-a) * stdAddChar a from by
      exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun a => by simp)]
    rw [gaussSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [show χ (-a) = χ (-1) * χ a from by
      rw [show -a = -1 * a by ring, map_mul]]
    ring
  have hN : (N : ℂ) = gaussSum χ stdAddChar *
      (χ (-1) * gaussSum χ stdAddChar) := by
    rw [← hS, ← hcalc]
    exact hdft.symm
  have hneg : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul]
    norm_num
  calc gaussSum χ stdAddChar ^ 2
      = 1 * gaussSum χ stdAddChar ^ 2 := by ring
    _ = (χ (-1) * χ (-1)) * gaussSum χ stdAddChar ^ 2 := by rw [hneg]
    _ = χ (-1) * (gaussSum χ stdAddChar *
          (χ (-1) * gaussSum χ stdAddChar)) := by ring
    _ = χ (-1) * (N : ℂ) := by rw [← hN]

/-- The modulus of a character value at a unit is one. -/
lemma norm_apply_of_unit (χ : DirichletCharacter ℂ N) {a : ZMod N}
    (ha : IsUnit a) : ‖χ a‖ = 1 := by
  have h1 : ha.unit ^ Fintype.card (ZMod N)ˣ = 1 := pow_card_eq_one
  have hpowU : χ.toUnitHom ha.unit ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow, h1, map_one]
  have hpow : χ a ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← ha.unit_spec, ← MulChar.coe_toUnitHom χ ha.unit, ← Units.val_pow_eq_pow_val,
      hpowU, Units.val_one]
  have hcard : Fintype.card (ZMod N)ˣ ≠ 0 := Fintype.card_ne_zero
  exact Complex.norm_eq_one_of_pow_eq_one hpow hcard

/-- For a primitive quadratic Dirichlet character, `||tau(chi)||^2 = N`. -/
theorem dirichletGaussSum_norm_sq {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (hχ2 : χ.IsQuadratic) :
    ‖gaussSum χ stdAddChar‖ ^ 2 = (N : ℝ) := by
  have hsq := dirichletGaussSum_sq hχ hχ2
  have hnormχ : ‖χ (-1)‖ = 1 :=
    norm_apply_of_unit χ (isUnit_neg_one (α := ZMod N))
  calc ‖gaussSum χ stdAddChar‖ ^ 2 = ‖gaussSum χ stdAddChar ^ 2‖ := by rw [norm_pow]
    _ = ‖χ (-1) * (N : ℂ)‖ := by rw [hsq]
    _ = ‖χ (-1)‖ * ‖(N : ℂ)‖ := norm_mul _ _
    _ = (N : ℝ) := by rw [hnormχ, Complex.norm_natCast, one_mul]

/-- Fourier expansion of a primitive quadratic Dirichlet character. -/
theorem char_eq_gaussSum_mul_sum {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (hχ2 : χ.IsQuadratic) (j : ZMod N) :
    χ j = (gaussSum χ stdAddChar / (N : ℂ)) *
      ∑ a : ZMod N, χ a * stdAddChar (-(a * j)) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hcalc := dft_dft_eq_gauss_mul hχ hχ2 j
  have hdft : 𝓕 (𝓕 χ) j = (N : ℂ) * χ (-j) := by
    have := congr_fun (dft_dft χ) j
    simpa [smul_eq_mul] using this
  have hS : (∑ a : ZMod N, χ a * stdAddChar (a * j))
      = χ (-1) * ∑ a : ZMod N, χ a * stdAddChar (-(a * j)) := by
    rw [show (∑ a : ZMod N, χ a * stdAddChar (a * j))
        = ∑ a : ZMod N, χ (-a) * stdAddChar (-(a * j)) from by
      exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun a => by simp)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [show χ (-a) = χ (-1) * χ a from by
      rw [show -a = -1 * a by ring, map_mul]]
    ring
  have hχneg : χ (-1) ≠ 0 := by
    rw [MulChar.apply_ne_zero_iff]
    exact isUnit_neg_one
  have hχj : χ (-j) = χ (-1) * χ j := by
    rw [show -j = -1 * j by ring, map_mul]
  have hmain : (N : ℂ) * χ (-j) = gaussSum χ stdAddChar *
      ∑ a : ZMod N, χ a * stdAddChar (a * j) := hdft.symm.trans hcalc
  rw [hχj, hS] at hmain
  have hcancel : (N : ℂ) * χ j = gaussSum χ stdAddChar *
      ∑ a : ZMod N, χ a * stdAddChar (-(a * j)) := by
    have hcomm : χ (-1) * ((N : ℂ) * χ j)
        = χ (-1) * (gaussSum χ stdAddChar *
            ∑ a : ZMod N, χ a * stdAddChar (-(a * j))) := by
      calc χ (-1) * ((N : ℂ) * χ j) = (N : ℂ) * (χ (-1) * χ j) := by ring
        _ = gaussSum χ stdAddChar * (χ (-1) *
              ∑ a : ZMod N, χ a * stdAddChar (-(a * j))) := hmain
        _ = χ (-1) * (gaussSum χ stdAddChar *
              ∑ a : ZMod N, χ a * stdAddChar (-(a * j))) := by ring
    exact mul_left_cancel₀ hχneg hcomm
  rw [div_mul_eq_mul_div, eq_div_iff hN, mul_comm (χ j) (N : ℂ)]
  exact hcancel

/-- `sum` over `ZMod N` rewritten as a sum over natural representatives. -/
lemma sum_zmod_eq_sum_range (f : ZMod N → ℂ) :
    ∑ a : ZMod N, f a = ∑ m ∈ range N, f (m : ZMod N) := by
  symm
  refine Finset.sum_bij (fun m _ => (m : ZMod N)) ?_ ?_ ?_ ?_
  · intro m _
    simp
  · intro m hm m' hm' h
    have hmN : m < N := Finset.mem_range.mp hm
    have hm'N : m' < N := Finset.mem_range.mp hm'
    exact (ZMod.natCast_eq_natCast_iff m m' N).mp h |>.eq_of_lt_of_lt hmN hm'N
  · intro a _
    refine ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ?_⟩
    exact ZMod.natCast_zmod_val a
  · intro m _
    rfl

/-- Translating the argument of a sum over `ZMod N` does not change the sum. -/
lemma sum_shift (f : ZMod N → ℂ) (c : ZMod N) :
    ∑ a : ZMod N, f (a + c) = ∑ a : ZMod N, f a :=
  Fintype.sum_equiv (Equiv.addRight c) (fun a => f (a + c)) f (fun _ => rfl)

/-- A full period of a nontrivial Dirichlet character sums to zero. -/
lemma sum_range_shift_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (c : ℕ) :
    ∑ i ∈ range N, χ ((c + i : ℕ) : ZMod N) = 0 := by
  rw [show (∑ i ∈ range N, χ ((c + i : ℕ) : ZMod N))
      = ∑ i ∈ range N, χ ((i : ZMod N) + (c : ZMod N)) by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_add, add_comm]]
  rw [← sum_zmod_eq_sum_range (fun a : ZMod N => χ (a + (c : ZMod N)))]
  rw [sum_shift, MulChar.sum_eq_zero_of_ne_one hχ]

/-- Character values have norm at most one. -/
lemma norm_apply_le_one (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · exact le_of_eq (norm_apply_of_unit χ ha)
  · rw [MulChar.map_nonunit χ ha]
    simp

/-- Elementary interval bound, in shifted form. -/
lemma interval_shift_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c H : ℕ) :
    ‖∑ i ∈ range H, χ (((c + i) : ℕ) : ZMod N)‖ ≤ (N : ℝ) := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    rcases lt_or_ge H N with hH | hH
    · calc ‖∑ i ∈ range H, χ ((c + i : ℕ) : ZMod N)‖
          ≤ ∑ i ∈ range H, ‖χ ((c + i : ℕ) : ZMod N)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range H, (1 : ℝ) :=
            sum_le_sum (fun i _ => norm_apply_le_one χ _)
        _ = (H : ℝ) := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt hH
    · have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      have hsplit : ∑ i ∈ range H, χ (((c + i) : ℕ) : ZMod N)
          = ∑ i ∈ range (H - N), χ (((c + i) : ℕ) : ZMod N)
            + ∑ i ∈ range N, χ (((c + (H - N) + i) : ℕ) : ZMod N) := by
        simpa [Nat.sub_add_cancel hH, Nat.add_assoc] using
          (Finset.sum_range_add (fun i => χ (((c + i) : ℕ) : ZMod N)) (H - N) N)
      rw [hsplit]
      have hzero : ∑ i ∈ range N, χ (((c + (H - N) + i) : ℕ) : ZMod N) = 0 :=
        sum_range_shift_eq_zero hχ (c + (H - N))
      rw [hzero, add_zero]
      exact ih (H - N) (by omega)

/-- `Icc 1 H` sums rewritten as a shifted `range H` sum. -/
lemma sum_Icc_one_eq_sum_range (f : ℕ → ℂ) (H : ℕ) :
    ∑ v ∈ Icc 1 H, f v = ∑ i ∈ range H, f (i + 1) := by
  symm
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have hiH : i < H := Finset.mem_range.mp hi
    simp only [mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro v hv
    have h1 : 1 ≤ v := (mem_Icc.mp hv).1
    have h2 : v ≤ H := (mem_Icc.mp hv).2
    exact ⟨v - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

/-- The elementary period-sum cancellation bound
`||sum_{v=1}^H chi(v)|| <= N`. -/
theorem intervalSum_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (H : ℕ) :
    ‖∑ v ∈ Icc 1 H, χ (v : ZMod N)‖ ≤ (N : ℝ) := by
  rw [sum_Icc_one_eq_sum_range (fun v => χ (v : ZMod N)) H]
  simpa [Nat.add_comm] using interval_shift_norm_le χ hχ 1 H

end EllipticCoverage.M2PolyaVinogradov
