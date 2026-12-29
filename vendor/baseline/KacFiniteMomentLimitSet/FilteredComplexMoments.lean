import KacFiniteMomentLimitSet.ComplexGaussianMomentBound
import KacFiniteMomentLimitSet.FilteredComplexSecondMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem filteredGaussianComplexProcess_uniform_power_moments (k : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < M ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ → ∀ n : ℕ,
        Integrable (fun sample => ‖filteredGaussianComplexProcess P sample z‖ ^ n) gaussianCoefficientMeasure ∧
        (∫ sample, ‖filteredGaussianComplexProcess P sample z‖ ^ n ∂gaussianCoefficientMeasure) ≤
          M * (2 : ℝ) ^ n * (n.factorial : ℝ) := by
  obtain ⟨ρ, C, hρ, hρ₁, hC, hSecond⟩ := filteredGaussianComplexProcess_uniform_second_moment k
  refine ⟨ρ, 4 * Real.exp (C / 2), hρ, hρ₁, by positivity, ?_⟩
  intro P hP hDegree u hu z hz n
  have hSmall : ‖z - (u : ℂ)‖ ≤ 1 / 4 := hz.trans (hρ₁.trans (by norm_num))
  obtain ⟨hRe, hIm, _⟩ := complex_disk_real_geometry hu hSmall
  have hWeights := filteredComplexWeight_absolute_summable P hRe hIm
  have hFormula := (complexGaussianWeightedSeries_second_moment hWeights).2
  simp_rw [← filteredGaussianComplexProcess_eq_weightedSeries] at hFormula
  have hVariance : (∑' j, ‖filteredComplexWeight P z j‖ ^ 2) ≤ C :=
    hFormula.symm.trans_le (hSecond P hP hDegree u hu z hz).2
  have h := complexGaussianWeightedSeries_norm_power_moment hWeights hVariance n
  simp_rw [← filteredGaussianComplexProcess_eq_weightedSeries] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

end KacFiniteMomentLimitSet
