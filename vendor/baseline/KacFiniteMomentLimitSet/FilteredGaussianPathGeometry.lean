import KacFiniteMomentLimitSet.FilteredGaussianHolomorphic
import KacFiniteMomentLimitSet.FilteredDerivativeUpper
import KacFiniteMomentLimitSet.FilteredCovarianceDecay
import KacFiniteMomentLimitSet.AEPathDerivative

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def filteredGaussianProcessDeriv (P : ℝ[X]) (u : ℝ) (ω : ℕ → ℝ) : ℝ :=
  deriv (fun t => filteredGaussianProcess P t ω) u

theorem filteredGaussianProcessDeriv_ae_eq_L2 {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    filteredGaussianProcessDeriv P u =ᵐ[gaussianCoefficientMeasure] filteredGaussianDerivativeL2 P u := by
  have hDiff : ∀ᵐ ω ∂gaussianCoefficientMeasure, DifferentiableAt ℝ (fun t => filteredGaussianProcess P t ω) u := by
    filter_upwards [filteredGaussianProcess_analytic_real_ae] with ω hω
    exact (hω P hP u hu).differentiableAt
  exact (l2_derivative_ae_of_ae_path_derivative (filteredGaussianProcessL2 P) (filteredGaussianProcess P) u
    (filteredGaussianDerivativeL2 P u) (hasDerivAt_filteredGaussianProcessL2 hP hu) hDiff
    (fun t => (filteredGaussianProcess_ae_eq_L2 P t).symm)).symm

theorem filteredGaussianProcess_mean (P : ℝ[X]) (u : ℝ) :
    (∫ ω, filteredGaussianProcess P u ω ∂gaussianCoefficientMeasure) = 0 := by
  rw [integral_congr_ae (filteredGaussianProcess_ae_eq_L2 P u), filteredGaussianProcessL2_mean]

theorem filteredGaussianProcess_variance {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    variance (filteredGaussianProcess P u) gaussianCoefficientMeasure = 1 := by
  rw [variance_congr (filteredGaussianProcess_ae_eq_L2 P u), filteredGaussianProcessL2_variance hP hu]

theorem filteredGaussianProcessDeriv_mean {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    (∫ ω, filteredGaussianProcessDeriv P u ω ∂gaussianCoefficientMeasure) = 0 := by
  rw [integral_congr_ae (filteredGaussianProcessDeriv_ae_eq_L2 hP hu), filteredGaussianDerivativeL2_mean]

theorem filteredGaussianProcessDeriv_variance_uniform (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      c ≤ variance (filteredGaussianProcessDeriv P u) gaussianCoefficientMeasure ∧
      variance (filteredGaussianProcessDeriv P u) gaussianCoefficientMeasure ≤ C := by
  obtain ⟨c, hc, hLower⟩ := filteredGaussianDerivativeL2_variance_uniform_lower k
  obtain ⟨C, hC, hUpper⟩ := filteredGaussianDerivativeL2_variance_uniform_upper k
  refine ⟨c, C, hc, hC, ?_⟩
  intro P hP hDegree u hu
  rw [variance_congr (filteredGaussianProcessDeriv_ae_eq_L2 hP hu)]
  exact ⟨hLower P hP hDegree u hu, hUpper P hP hDegree u hu⟩

theorem filteredGaussianProcess_covariance_uniform_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℝ[X], P ≠ 0 → Q ≠ 0 → P.natDegree ≤ k → Q.natDegree ≤ k →
      ∀ u v : ℝ, 2 ≤ u → 2 ≤ v →
      |covariance (filteredGaussianProcess P u) (filteredGaussianProcess Q v) gaussianCoefficientMeasure| ≤
        C * Real.exp (-|u - v|) := by
  obtain ⟨C, hC, hDecay⟩ := filteredGaussianProcessL2_covariance_uniform_decay k
  refine ⟨C, hC, ?_⟩
  intro P Q hP hQ hPk hQk u v hu hv
  rw [covariance_congr_ae_real (filteredGaussianProcess_ae_eq_L2 P u) (filteredGaussianProcess_ae_eq_L2 Q v)]
  exact hDecay P Q hP hQ hPk hQk u v hu hv

end KacFiniteMomentLimitSet
