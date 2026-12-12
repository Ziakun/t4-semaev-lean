-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

/-!
# The Jacobi character is a primitive quadratic character

For odd squarefree `s` we build the Dirichlet character
`a |-> jacobiSym (a.val) s` on `ZMod s` and prove that it is quadratic and
primitive.  Primitivity is reduced to the following test: for each prime
`p | s` we exhibit a unit `u` of `ZMod s` that is trivial modulo `s / p` but on
which the character takes the value `-1`.  Such a unit is produced from the
Chinese remainder theorem together with the existence of a non-square modulo an
odd prime `p`.
-/

open Nat MulChar

namespace EllipticCoverage.M2PVClose

/-- The Jacobi character modulo `s`, `a |-> (a | s)`, viewed as a Dirichlet
character with values in `ℂ`. -/
noncomputable def jacobiChar (s : ℕ) [NeZero s] : DirichletCharacter ℂ s where
  toFun := fun a => (jacobiSym (a.val : ℤ) s : ℂ)
  map_one' := by
    have hval : ((1 : ZMod s).val : ℤ) = (1 : ℤ) % (s : ℤ) := by
      rw [ZMod.val_one_eq_one_mod]
      exact Int.natCast_mod 1 s
    rw [hval, ← jacobiSym.mod_left (1 : ℤ) s, jacobiSym.one_left]
    norm_num
  map_mul' := by
    intro a b
    have h1 : ((a.val * b.val : ℕ) : ZMod s) = (((a * b).val : ℕ) : ZMod s) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hmod : (a.val * b.val) % s = (a * b).val % s :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have hem : ((a.val * b.val : ℕ) : ℤ) % (s : ℤ) = (((a * b).val : ℕ) : ℤ) % (s : ℤ) := by
      rw [← Int.natCast_mod, ← Int.natCast_mod, hmod]
    have hcalc : jacobiSym ((a * b).val : ℤ) s
        = jacobiSym (a.val : ℤ) s * jacobiSym (b.val : ℤ) s := by
      rw [← jacobiSym.mod_left' hem]
      push_cast
      rw [jacobiSym.mul_left]
    rw [hcalc]
    push_cast
    ring
  map_nonunit' := by
    intro a ha
    have hcop : ¬ (a.val).Coprime s := fun hc => ha (by
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime a.val s).mpr hc)
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr]
    · norm_num
    · rw [Int.gcd_def (a.val : ℤ) (s : ℤ)]
      simp only [Int.natAbs_natCast]
      exact hcop

/-- The Jacobi character takes values in `{0, 1, -1}`. -/
lemma jacobiChar_isQuadratic (s : ℕ) [NeZero s] : (jacobiChar s).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · have hcop : (a.val).Coprime s := by
      rw [← ZMod.isUnit_iff_coprime]
      rwa [ZMod.natCast_zmod_val]
    have hg : ((a.val : ℤ)).gcd (s : ℤ) = 1 := by
      rw [Int.gcd_def (a.val : ℤ) (s : ℤ)]
      simp only [Int.natAbs_natCast]
      exact hcop
    rcases jacobiSym.eq_one_or_neg_one hg with h | h
    · right; left
      change (jacobiSym (a.val : ℤ) s : ℂ) = 1
      rw [h]; norm_num
    · right; right
      change (jacobiSym (a.val : ℤ) s : ℂ) = -1
      rw [h]; norm_num
  · left
    exact MulChar.map_nonunit (jacobiChar s) ha

/-- For an odd prime `p` dividing a squarefree `s`, there is a unit `a` modulo
`s` that is congruent to `1` modulo `s / p` and at which the Jacobi symbol
`(a | s)` equals `-1`. -/
lemma exists_unit_jacobi_neg_one {s p : ℕ} [NeZero s]
    (hp : p.Prime) (hps : p ∣ s) (hsq : Squarefree s) (hp2 : p ≠ 2) :
    ∃ a : ℕ, a.Coprime s ∧ (a : ZMod (s / p)) = 1 ∧ jacobiSym (a : ℤ) s = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  set d := s / p with hd
  have hdp : d * p = s := Nat.div_mul_cancel hps
  have hdnz : d ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hdp
    exact (NeZero.ne s) hdp.symm
  have hcop : p.Coprime d := by
    rw [hp.coprime_iff_not_dvd]
    intro hpd
    have hppd : p * p ∣ s := by
      have : p * p ∣ p * d := mul_dvd_mul_left p hpd
      rwa [mul_comm p d, hdp] at this
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hppd
  obtain ⟨g, hgnsq⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hg0 : g ≠ 0 := by
    intro h0
    exact hgnsq (h0 ▸ ⟨0, by simp⟩)
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop g.val 1
  have had : a.Coprime d :=
    coprime_of_mul_modEq_one 1 (by simpa using ha2.mul (Nat.ModEq.refl 1))
  have hap : a.Coprime p := by
    have hcast : (a : ZMod p) = g := by
      rw [← ZMod.natCast_zmod_val g]
      exact (ZMod.natCast_eq_natCast_iff a g.val p).mpr ha1
    rw [← ZMod.isUnit_iff_coprime, hcast]
    exact isUnit_iff_ne_zero.mpr hg0
  have has : a.Coprime s := by
    rw [← hdp]
    exact had.mul_right hap
  have hacast : (a : ZMod d) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff a 1 d).mpr ha2
  have hjd : jacobiSym (a : ℤ) d = 1 := by
    have hmod_d : (a : ℤ) % (d : ℤ) = (1 : ℤ) % (d : ℤ) := Int.natCast_modEq_iff.mpr ha2
    rw [jacobiSym.mod_left (a : ℤ) d, hmod_d, ← jacobiSym.mod_left (1 : ℤ) d,
      jacobiSym.one_left]
  have hjp : jacobiSym (a : ℤ) p = -1 := by
    have hmod_p : (a : ℤ) % (p : ℤ) = ((g.val : ℕ) : ℤ) % (p : ℤ) :=
      Int.natCast_modEq_iff.mpr ha1
    rw [jacobiSym.mod_left (a : ℤ) p, hmod_p, ← jacobiSym.mod_left ((g.val : ℕ) : ℤ) p]
    exact (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := (g.val : ℤ)) (p := p)).mpr (by
      simpa using hgnsq)
  have hjs : jacobiSym (a : ℤ) s = -1 := by
    rw [← hdp, jacobiSym.mul_right' (a : ℤ) hdnz hp.ne_zero, hjd, hjp]
    norm_num
  exact ⟨a, has, hacast, hjs⟩

/-- The Jacobi character does not factor through `s / p` for any prime `p | s`. -/
lemma not_factorsThrough_div {s p : ℕ} [NeZero s]
    (hps : p ∣ s)
    (a : ℕ) (has : a.Coprime s) (hacast : (a : ZMod (s / p)) = 1)
    (hjs : jacobiSym (a : ℤ) s = -1) :
    ¬ (jacobiChar s).FactorsThrough (s / p) := by
  intro hfac
  have hdvd : s / p ∣ s := Nat.div_dvd_of_dvd hps
  let u : (ZMod s)ˣ := ZMod.unitOfCoprime a has
  have hux : (u : ZMod s) = (a : ZMod s) := ZMod.coe_unitOfCoprime a has
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).mp hfac
  have hu_ker : u ∈ (ZMod.unitsMap hdvd).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [ZMod.unitsMap_val hdvd, Units.val_one]
    show ((u : ZMod s).cast : ZMod (s / p)) = 1
    rw [hux, ZMod.cast_natCast hdvd]
    exact hacast
  have hchi1 : (jacobiChar s) (u : ZMod s) = 1 := by
    have hmem := hker hu_ker
    rw [MonoidHom.mem_ker] at hmem
    have := congrArg (fun z : ℂˣ => (z : ℂ)) hmem
    simpa [MulChar.coe_toUnitHom] using this
  have hmod : ((u : ZMod s)).val ≡ a [MOD s] := by
    rw [← ZMod.natCast_eq_natCast_iff ((u : ZMod s)).val a s]
    rw [ZMod.natCast_zmod_val, hux]
  have hval_mod : (((u : ZMod s)).val : ℤ) % (s : ℤ) = (a : ℤ) % (s : ℤ) :=
    Int.natCast_modEq_iff.mpr hmod
  have hchix : (jacobiChar s) (u : ZMod s) = -1 := by
    show (jacobiSym ((u : ZMod s).val : ℤ) s : ℂ) = -1
    rw [jacobiSym.mod_left' hval_mod, hjs]
    norm_num
  rw [hchix] at hchi1
  norm_num at hchi1

/-- Since `s` is squarefree, a character that factors through a proper divisor
`d | s` would also factor through some `s / p` with `p` prime. -/
lemma not_factorsThrough_of_dvd {s d : ℕ} [NeZero s]
    (hsq : Squarefree s)
    (h : ∀ p, p.Prime → p ∣ s → ¬ (jacobiChar s).FactorsThrough (s / p))
    (hdvd : d ∣ s) (hdne : d ≠ s) : ¬ (jacobiChar s).FactorsThrough d := by
  intro hfac
  have hspos : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hqne1 : s / d ≠ 1 := by
    intro hq
    apply hdne
    rw [← Nat.div_mul_cancel hdvd, hq, one_mul]
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hqne1
  have hps : p ∣ s := hpq.trans (Nat.div_dvd_of_dvd hdvd)
  have hpd : ¬ p ∣ d := by
    intro hpd
    apply (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
    have hpp : p * p ∣ d * (s / d) := mul_dvd_mul hpd hpq
    rwa [mul_comm d (s / d), Nat.div_mul_cancel hdvd] at hpp
  have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
  have hdsp : d ∣ s / p := by
    have : d ∣ (s / p) * p := by
      rw [Nat.div_mul_cancel hps]
      exact hdvd
    exact hcop.dvd_of_dvd_mul_right this
  exact h p hp hps
    (DirichletCharacter.FactorsThrough.mono (jacobiChar s) hfac hdsp (Nat.div_dvd_of_dvd hps))

/-- The Jacobi character of an odd squarefree modulus is primitive. -/
lemma jacobiChar_isPrimitive (s : ℕ) [NeZero s] (hodd : Odd s) (hsq : Squarefree s) :
    (jacobiChar s).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  apply Nat.le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne s))
      (DirichletCharacter.conductor_dvd_level (jacobiChar s))
  · by_contra hle
    rw [not_le] at hle
    exact not_factorsThrough_of_dvd hsq
      (fun p hp hps => by
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hps)
        obtain ⟨a, has, hacast, hjs⟩ := exists_unit_jacobi_neg_one hp hps hsq hp2
        exact not_factorsThrough_div hps a has hacast hjs)
      (DirichletCharacter.conductor_dvd_level (jacobiChar s)) (Nat.ne_of_lt hle)
      (DirichletCharacter.factorsThrough_conductor (jacobiChar s))

end EllipticCoverage.M2PVClose
