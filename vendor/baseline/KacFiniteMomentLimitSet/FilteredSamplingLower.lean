import KacFiniteMomentLimitSet.FilteredJetExpansion
import KacFiniteMomentLimitSet.GaussianJetNormBound
import KacFiniteMomentLimitSet.SpectralGridJetLower

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

theorem filteredJetCoefficient_square_lower (k : ℕ) {P : ℝ[X]} (hP : P ≠ 0)
    (hDegree : P.natDegree ≤ k) {u : ℝ} (hu : 2 ≤ u) :
    (gaussianJetNormBudget k)⁻¹ ≤ ∑ q : Fin (k + 1), filteredJetCoefficient k P q.val u ^ 2 := by
  apply gaussianSech_unit_jet_coefficient_lower k (by linarith only [hu])
  rw [← filteredGaussianProcessL2_eq_jet_sum k P hDegree (by linarith only [hu])]
  exact filteredGaussianProcessL2_norm_sq hP hu

theorem filteredGaussian_grid_variance_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ v : Fin N → ℝ, ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b → b ≤ 1 →
      ((c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) *
        (∑ i : Fin N, v i ^ 2) ≤
      variance (∑ i : Fin N, v i • filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) :
        Lp ℝ 2 gaussianCoefficientMeasure) gaussianCoefficientMeasure := by
  obtain ⟨c, hc, hLower⟩ := gaussianSech_grid_higher_jet_variance_lower k
  refine ⟨c * Real.pi * (gaussianJetNormBudget k)⁻¹,
    mul_pos (mul_pos hc Real.pi_pos) (inv_pos.mpr (gaussianJetNormBudget_positive k)), ?_⟩
  intro N P hP hDegree v u₀ b hu₀ hb hb₁
  let t : Fin N → ℝ := fun i => u₀ + b * (i.val : ℝ)
  let a : Fin N → Fin (k + 1) → ℝ := fun i q => v i * filteredJetCoefficient k (P i) q.val (t i)
  have ht (i : Fin N) : 2 ≤ t i :=
    hu₀.trans (le_add_of_nonneg_right (mul_nonneg hb.le (Nat.cast_nonneg _)))
  have hG := hLower N a u₀ b (by linarith only [hu₀]) hb hb₁
  have hCoeff : (gaussianJetNormBudget k)⁻¹ * (∑ i : Fin N, v i ^ 2) ≤
      ∑ i : Fin N, ∑ q : Fin (k + 1), a i q ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hRow := mul_le_mul_of_nonneg_left
      (filteredJetCoefficient_square_lower k (hP i) (hDegree i) (ht i)) (sq_nonneg (v i))
    convert hRow using 1
    · ring
    · dsimp only [a]
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
  have hSum :
      (∑ i : Fin N, v i • filteredGaussianProcessL2 (P i) (t i) : Lp ℝ 2 gaussianCoefficientMeasure) =
      ∑ p : Fin N × Fin (k + 1), a p.1 p.2 • gaussianSechHigherJetL2 p.2.val (t p.1) := by
    calc
      _ = ∑ i : Fin N, v i • (∑ q : Fin (k + 1),
          filteredJetCoefficient k (P i) q.val (t i) • gaussianSechHigherJetL2 q.val (t i)) := by
        apply sum_congr rfl
        intro i _
        rw [filteredGaussianProcessL2_eq_jet_sum k (P i) (hDegree i) (by linarith only [ht i])]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [a, smul_sum, smul_smul]
  have hK : 0 ≤ (c * Real.pi / b) *
      Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b)) := by positivity
  have h := (mul_le_mul_of_nonneg_left hCoeff hK).trans hG
  rw [← hSum] at h
  convert h using 1
  ring

end KacFiniteMomentLimitSet
