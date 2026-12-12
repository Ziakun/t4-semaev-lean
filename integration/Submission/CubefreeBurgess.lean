-- SPDX-License-Identifier: Apache-2.0
module

public import Submission.Work.LinnikAreas.charSum_of_moment_all_k
public import Submission.Work.LinnikAreas.moment_cubefree_all_r
public import Submission.Commons.NumberTheory.DirichletCharacter.burgess_charSum_order_of_cubefree
public import Submission.Commons.NumberTheory.DirichletCharacter.weil_bound_poly

@[expose] public section

namespace Submission.CubefreeBurgess

/-- **Burgess (1963) / Heath-Brown Lemma 2.1, cube-free moduli, all `k ≥ 2`**:
for every `ε > 0` and integer `k ≥ 2`, there exists `C > 0` such that for every
cube-free `q`, every primitive non-principal `χ mod q`, and all `1 ≤ N`, `1 ≤ H ≤ q`,
`‖∑ n ∈ (N, N+H], χ(n)‖ ≤ C * q^{(k+1)/(4k²) + ε} * H^{1 - 1/k}`. -/
theorem cubefree_charSum_all_k (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ q) →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ {N H : ℕ}, 1 ≤ N → 1 ≤ H → H ≤ q →
        ‖∑ n ∈ Finset.Ioc N (N + H), χ n‖ ≤
          C * (q : ℝ) ^ ((((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2)) + ε)
            * (H : ℝ) ^ (1 - 1 / (k : ℝ)) :=
  Work.LinnikAreas.charSum_of_moment_all_k
    (fun r hr ε' hε' => Work.LinnikAreas.moment_cubefree_all_r r (by omega) ε' hε') hε k hk

end Submission.CubefreeBurgess
