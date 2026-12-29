import KacFiniteMomentLimitSet.FilteredSamplingLower
import KacFiniteMomentLimitSet.FilteredSamplingUpper
import KacFiniteMomentLimitSet.MatrixCoercivity
import KacFiniteMomentLimitSet.CenteredL2Gram

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Matrix

namespace KacFiniteMomentLimitSet

noncomputable def filteredGaussianSamplingCovariance (N : ℕ) (P : Fin N → ℝ[X]) (u₀ b : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gram ℝ (fun i : Fin N => filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)))

theorem filteredGaussianSamplingCovariance_entry (N : ℕ) (P : Fin N → ℝ[X]) (u₀ b : ℝ) (i j : Fin N) :
    filteredGaussianSamplingCovariance N P u₀ b i j =
      covariance (filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)))
        (filteredGaussianProcessL2 (P j) (u₀ + b * (j.val : ℝ))) gaussianCoefficientMeasure :=
  (centered_l2_covariance_gram _ (fun i => filteredGaussianProcessL2_mean (P i) _) i j).symm

theorem filteredGaussianSamplingCovariance_quadratic (N : ℕ) (P : Fin N → ℝ[X]) (u₀ b : ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ (filteredGaussianSamplingCovariance N P u₀ b *ᵥ v) =
      variance (∑ i : Fin N, v i • filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) :
        Lp ℝ 2 gaussianCoefficientMeasure) gaussianCoefficientMeasure :=
  (centered_l2_weighted_variance_gram _ (fun i => filteredGaussianProcessL2_mean (P i) _) v).symm

theorem filteredGaussianSamplingCovariance_bounds (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b → b ≤ 1 →
      ∀ v : Fin N → ℝ,
      ((c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) *
        (∑ i : Fin N, v i ^ 2) ≤ v ⬝ᵥ (filteredGaussianSamplingCovariance N P u₀ b *ᵥ v) ∧
      v ⬝ᵥ (filteredGaussianSamplingCovariance N P u₀ b *ᵥ v) ≤
        (C * (1 + b⁻¹)) * (∑ i : Fin N, v i ^ 2) := by
  obtain ⟨c, hc, hLower⟩ := filteredGaussian_grid_variance_lower k
  obtain ⟨C, hC, hUpper⟩ := filteredGaussian_grid_variance_upper k
  refine ⟨c, C, hc, hC, ?_⟩
  intro N P hP hDegree u₀ b hu₀ hb hb₁ v
  rw [filteredGaussianSamplingCovariance_quadratic]
  exact ⟨hLower N P hP hDegree v u₀ b hu₀ hb hb₁, hUpper N P hP hDegree v u₀ b hu₀ hb⟩

theorem filteredGaussianSamplingCovariance_positive_determinant (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b → b ≤ 1 →
      (filteredGaussianSamplingCovariance N P u₀ b).PosDef ∧
      (((c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) ^ N ≤
        (filteredGaussianSamplingCovariance N P u₀ b).det) := by
  obtain ⟨c, C, hc, _, hBounds⟩ := filteredGaussianSamplingCovariance_bounds k
  refine ⟨c, hc, ?_⟩
  intro N P hP hDegree u₀ b hu₀ hb hb₁
  have hHermitian := Matrix.isHermitian_gram ℝ
    (fun i : Fin N => filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)))
  have hLower := fun v => (hBounds N P hP hDegree u₀ b hu₀ hb hb₁ v).1
  have hPositive : 0 < (c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b)) := by positivity
  refine ⟨real_matrix_posDef_of_quadratic_lower hHermitian hPositive hLower, ?_⟩
  simpa only [Fintype.card_fin] using
    real_hermitian_determinant_lower_of_quadratic hHermitian hPositive.le hLower

end KacFiniteMomentLimitSet
