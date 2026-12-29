import KacFiniteMomentLimitSet.GeometricMomentUniform

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem polynomial_geometric_square_norm (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∀ P : ℝ[X], P.natDegree ≤ k →
      Summable (fun n : ℕ => P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) ∧
      c * (∑ i : Fin (k + 1), (P.coeff i.val / τ ^ i.val) ^ 2) ≤
        τ * (∑' n : ℕ, P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) ∧
      τ * (∑' n : ℕ, P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) ≤
        C * (∑ i : Fin (k + 1), (P.coeff i.val / τ ^ i.val) ^ 2) := by
  obtain ⟨c, C, hc, hC, hUniform⟩ := geometricMomentForm_uniform_bounds (k + 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨c, C, hc, hC, ?_⟩
  intro τ hτ hτ₁ P hDegree
  let v : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun i => P.coeff i.val / τ ^ i.val)
  have hV (i : Fin (k + 1)) : v i = P.coeff i.val / τ ^ i.val := rfl
  have hPoint (n : ℕ) : (∑ i : Fin (k + 1), v i * (τ * (n : ℝ)) ^ i.val) = P.eval (n : ℝ) := by
    calc
      _ = ∑ i : Fin (k + 1), P.coeff i.val * (n : ℝ) ^ i.val := by
        apply sum_congr rfl
        intro i _
        rw [hV, mul_pow]
        field_simp [hτ.ne']
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i * (n : ℝ) ^ i) (k + 1)]
        exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hDegree) (n : ℝ)).symm
  obtain ⟨hSummable, hForm⟩ := geometricMomentForm_series (k + 1) hτ (by linarith only [hτ₁] : τ < 1) (fun i => v i)
  simp_rw [hPoint] at hSummable hForm
  have hBounds := hUniform τ ⟨hτ.le, hτ₁⟩ v
  rw [hForm] at hBounds
  simp_rw [hV] at hBounds
  exact ⟨hSummable, hBounds.1, hBounds.2⟩

end KacFiniteMomentLimitSet
