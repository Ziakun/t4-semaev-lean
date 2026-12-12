-- SPDX-License-Identifier: Apache-2.0
module

public import T4.SignFibres
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

/-! ## OrbitNorm -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Orbit

theorem norm_conj {p : ℕ} [Fact p.Prime] (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (u : PadicAlgCl p) : ‖σ u‖ = ‖u‖ := by
  simpa only [PadicAlgCl.spectralNorm_eq] using (spectralNorm_eq_of_equiv σ u).symm

/-- A bound on the set of conjugates controls how close to one the
norm of a topologically nilpotent algebraic element can be. -/
theorem norm_pow_le {p : ℕ} [Fact p.Prime] {u : PadicAlgCl p}
    (hu : ‖u‖ < 1) (s : Finset (PadicAlgCl p))
    (hs : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u ∈ s)
    {d : ℕ} (hd : s.card ≤ d) : ‖u‖ ^ d ≤ (p : ℝ)⁻¹ := by
  classical
  let t := s.filter fun y => ∃ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u = y
  have hmem : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u ∈ t :=
    fun σ => Finset.mem_filter.mpr ⟨hs σ, σ, rfl⟩
  have hne : t.Nonempty := ⟨_, hmem 1⟩
  have hsize : t.card ≤ d := le_trans (Finset.card_filter_le _ _) hd
  have hfix : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ (∏ y ∈ t, y) = ∏ y ∈ t, y := by
    intro σ
    have himg : t.image σ = t := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hx).2
        exact hmem (τ.trans σ)
      · intro hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_image.mpr ⟨_, hmem (τ.trans σ.symm), σ.apply_symm_apply (τ u)⟩
    rw [map_prod]
    have hprod := Finset.prod_image (s := t) (f := fun y : PadicAlgCl p => y) σ.injective.injOn
    rw [himg] at hprod
    exact hprod.symm
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ_[p]) (∏ y ∈ t, y)).mpr hfix
  have heq : ‖x‖ = ‖u‖ ^ t.card := by
    calc
      ‖x‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ := (PadicAlgCl.norm_extends p x).symm
      _ = ∏ y ∈ t, ‖y‖ := by rw [hx, norm_prod]
      _ = ∏ _y ∈ t, ‖u‖ := by
        refine Finset.prod_congr rfl ?_
        intro y hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact norm_conj τ u
      _ = ‖u‖ ^ t.card := Finset.prod_const _
  have hlt : ‖x‖ < 1 := heq ▸ pow_lt_one₀ (norm_nonneg _) hu (Finset.card_pos.mpr hne).ne'
  have hbound : ‖x‖ ≤ (p : ℝ)⁻¹ := by
    rw [← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using hlt
  rw [heq] at hbound
  exact (pow_le_pow_of_le_one (norm_nonneg _) hu.le hsize).trans hbound

end T4.Orbit
end

/-! ## ConjPoint -/
section
/-! Coordinatewise conjugation and the orbit bound for signed sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Orbit
open WeierstrassCurve WeierstrassCurve.Affine
open EllipticCoverage.M1TwoTorsionSemaev T4.Signs T4.Separation

section Conjugation

variable {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]

private theorem pointMap_of_baseChange {k K : Type*} [Field k] [Field K] [Algebra k K]
    [DecidableEq K] (U : Affine k) (W : Affine K) (h : U⁄K = W) (f : K →ₐ[k] K) :
    ∃ φ : W.Point →+ W.Point, Function.Injective φ ∧
      ∀ P, (φ P).xCoord = f P.xCoord ∧ (φ P).yCoord = f P.yCoord := by
  subst W
  exact ⟨Point.map (W' := U) f, Point.map_injective f, fun P =>
    ⟨Point.xCoord_map f P, Point.yCoord_map f P⟩⟩

theorem exists_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
    ∃ φ : W.Point →+ W.Point, Function.Injective φ ∧
      ∀ P, (φ P).xCoord = σ P.xCoord ∧ (φ P).yCoord = σ P.yCoord := by
  let U := shortWeierstrass (A : ℚ_[p]) (B : ℚ_[p])
  have h : U⁄(PadicAlgCl p) = shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p) := by
    simp [U, shortWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  exact pointMap_of_baseChange U _ h σ.toAlgHom

noncomputable def conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
    W.Point →+ W.Point :=
  (exists_conjPoint A B σ).choose

theorem conjPoint_injective (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    Function.Injective (conjPoint A B σ) :=
  (exists_conjPoint A B σ).choose_spec.1

theorem xCoord_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (P : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point) :
    (conjPoint A B σ P).xCoord = σ P.xCoord :=
  ((exists_conjPoint A B σ).choose_spec.2 P).1

theorem yCoord_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (P : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point) :
    (conjPoint A B σ P).yCoord = σ P.yCoord :=
  ((exists_conjPoint A B σ).choose_spec.2 P).2

end Conjugation

theorem map_signedSum {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (f : G →+ H) (P : Fin n → G) (s : Fin n → Bool) :
    f (signedSum P s) = signedSum (fun i => f (P i)) s := by
  rw [signedSum, signedSum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases s i <;> simp

theorem exists_conjugate_set {p n : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type*} [AddCommGroup G] {Q : Fin n → G} {A B : ℤ}
    {P : Fin n → (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point}
    (hfix : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), ∀ i,
      conjPoint A B σ (P i) = P i ∨
        (conjPoint A B σ (P i) = -P i ∧ Q i = -Q i))
    (s : Fin n → Bool) (x₀ : ℤ) :
    ∃ S : Finset (PadicAlgCl p),
      (∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ ((signedSum P s).xCoord - (x₀ : PadicAlgCl p)) ∈ S) ∧
      S.card ≤ 2 ^ z Q := by
  classical
  let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
  let choices : Fin n → Finset W.Point := fun i =>
    if Q i = -Q i then {P i, -P i} else {P i}
  let g : (Fin n → W.Point) → PadicAlgCl p := fun T => (signedSum T s).xCoord - x₀
  refine ⟨(Fintype.piFinset choices).image g, ?_, ?_⟩
  · intro σ
    refine Finset.mem_image.mpr ⟨fun i => conjPoint A B σ (P i), ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      rcases hfix σ i with h | ⟨h, hi⟩
      · rw [h]
        unfold choices
        split <;> simp
      · rw [h]
        unfold choices
        rw [ite_eq_left hi]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · unfold g
      rw [map_sub, map_intCast, ← xCoord_conjPoint, map_signedSum]
  · refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i, (if Q i = -Q i then 2 else 1 : ℕ) := by
        refine Finset.prod_le_prod ?_
        intro i _
        unfold choices
        split
        · exact Finset.card_le_two
        · exact (Finset.card_singleton _).le
      _ = 2 ^ z Q := by rw [← Finset.prod_filter, Finset.prod_const]; rfl

end T4.Orbit
end

/-! ## ConjugateLifts -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace T4.Lift
open T4.Separation T4.Signs T4.Orbit WeierstrassCurve.Affine
variable {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type} [AddCommGroup G]
    {ρ : (Curve p A B).Point →+ G} {j : (ModCurve p A B).Point →+ G}

/-- Conjugation preserves reduction at an affine point whose reduction is
rational over the prime field. It can change the sign only at two-torsion. -/
theorem conjugate_lift (hr : Reduces ρ j) (hj : Function.Injective j)
    {P : (Curve p A B).Point} {Q : (ModCurve p A B).Point}
    {x y : ℤ} (hQ : xOpt Q = some (x : ZMod p))
    (hP : xOpt P = some (y : PadicAlgCl p)) (hrP : ρ P = j Q)
    (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    conjPoint A B σ P = P ∨ (conjPoint A B σ P = -P ∧ Q = -Q) := by
  obtain ⟨hQ0,hQx⟩ := xOpt_some.mp hQ
  obtain ⟨hP0,hPx⟩ := xOpt_some.mp hP
  have hn : conjPoint A B σ P ≠ 0 := fun h =>
    hP0 (conjPoint_injective A B σ (h.trans (map_zero _).symm))
  have hx : (conjPoint A B σ P).xCoord = P.xCoord := by
    rw [xCoord_conjPoint, hPx, map_intCast]
  rcases Point.eq_or_eq_neg_of_xCoord_eq hn hP0 hx with h | h
  · exact Or.inl h
  refine Or.inr ⟨h,hj ?_⟩
  obtain ⟨h1,h2⟩ := (hr P Q hP0 hQ0 x hQx).2.mp hrP
  have h' : ρ (conjPoint A B σ P) = j Q := by
    apply (hr _ Q hn hQ0 x hQx).2.mpr
    rw [hx, yCoord_conjPoint, ← map_natCast σ, ← map_sub, norm_conj]
    exact ⟨h1,h2⟩
  rw [h, map_neg, hrP] at h'
  rw [map_neg]
  exact h'.symm

theorem close_at_label {n : ℕ} (hr : Reduces ρ j)
    {P : Fin (n+1) → (Curve p A B).Point}
    {Q : Fin (n+1) → (ModCurve p A B).Point}
    {L : (ModCurve p A B).Point} {x₀ : ℤ} (hL : xOpt L = some (x₀ : ZMod p))
    (hrP : ∀ i, ρ (P i) = j (Q i)) (hi : Function.Injective (signedSum P))
    {s : Fin (n+1) → Bool} (hs : s ∈ reps Q L 0) :
    ‖(signedSum P s).xCoord - (x₀ : PadicAlgCl p)‖ < 1 := by
  obtain ⟨hL0,hLx⟩ := xOpt_some.mp hL
  apply (hr _ _ (signedSum_ne_zero hi s) hL0 x₀ hLx).1.mp
  have he : ρ (signedSum P s) = j (∑ i, signed Q s i) := by
    simp only [signedSum, signed, map_sum, apply_ite ρ, apply_ite j, map_neg, hrP]
  rw [he]
  rcases (mem_reps.mp hs).2 with h | h
  · exact Or.inl (congrArg j h)
  · exact Or.inr (by rw [h,map_neg])

theorem bound_at_label {n : ℕ} (hr : Reduces ρ j) (hj : Function.Injective j)
    {P : Fin (n+1) → (Curve p A B).Point}
    {Q : Fin (n+1) → (ModCurve p A B).Point}
    {L : (ModCurve p A B).Point} {x₀ : ℤ} (hL : xOpt L = some (x₀ : ZMod p))
    {x y : Fin (n+1) → ℤ} (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p))
    (hP : ∀ i, xOpt (P i) = some (y i : PadicAlgCl p))
    (hrP : ∀ i, ρ (P i) = j (Q i)) (hi : Function.Injective (signedSum P))
    {s : Fin (n+1) → Bool} (hs : s ∈ reps Q L 0) :
    ‖(signedSum P s).xCoord - (x₀ : PadicAlgCl p)‖ ^ (2 ^ z Q : ℕ) ≤ (p : ℝ)⁻¹ := by
  obtain ⟨S, hS, hcard⟩ := exists_conjugate_set (P := P) (Q := Q) (A := A) (B := B)
    (fun σ i => conjugate_lift hr hj (hQ i) (hP i) (hrP i) σ) s x₀
  exact norm_pow_le (close_at_label hr hL hrP hi hs) S hS hcard

end T4.Lift
end
