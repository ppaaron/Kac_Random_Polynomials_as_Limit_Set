import KacFiniteMomentLimitSet.FilteredPerturbationTail
import KacFiniteMomentLimitSet.GaussianOneFilter
import KacFiniteMomentLimitSet.MeasurableAeException

set_option autoImplicit false

open MeasureTheory Set Filter Polynomial KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_real_short_interval_uniform_count {κ c₀ C ρ ε : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hρ : 0 < ρ) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, 2 ≤ a → a ≤ b → b - a ≤ C * (1 + T ^ κ) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 2 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b ρ) →
          (∀ z ∈ closedRealTube a b ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc a b, (H (u : ℂ)).im = 0) →
          {u | u ∈ Icc a b ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.Finite ∧
            ({u | u ∈ Icc a b ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard : ℝ) ≤ ε * T := by
  classical
  obtain ⟨E₀, hE₀, hNull, hPath⟩ := measurable_exception_of_ae filteredGaussianProcess_one_ae_path
  have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by
    change (gaussianCoefficientMeasure E₀).toReal = 0
    rw [hNull, ENNReal.toReal_zero]
  filter_upwards [filtered_gaussian_perturbation_uniform_count 0 hκ hκ₁ hc₀ hC hρ hε D] with T hTail
  intro a b ha hab hLength
  obtain ⟨Eroot, hProb, hCounts⟩ := hTail 1 one_ne_zero (by simp) a b ha hab hLength
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset gaussianCoefficientMeasure Eroot
  have hProbE : gaussianCoefficientMeasure.real E ≤ 2 * Real.exp (-D * T) := by
    change (gaussianCoefficientMeasure E).toReal ≤ _
    rw [hMeasure]
    exact hProb
  refine ⟨E ∪ E₀, hMeas.union hE₀, ?_, ?_⟩
  · exact (measureReal_union_le E E₀).trans (by simpa only [hNullReal, add_zero] using hProbE)
  · intro sample hSample H hH hBound hReal
    have hs : sample ∉ Eroot := fun h => hSample (Or.inl (hSub h))
    have hs₀ : sample ∉ E₀ := fun h => hSample (Or.inr h)
    obtain ⟨hRegular, hMult⟩ := hCounts sample hs H hH hBound
    have hRoots : {u | u ∈ Icc a b ∧ (filteredGaussianComplexProcess 1 sample + H) (u : ℂ) = 0} =
        {u | u ∈ Icc a b ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0} := by
      ext u
      by_cases hu : u ∈ Icc a b
      · have hEq : (filteredGaussianComplexProcess 1 sample + H) (u : ℂ) =
            ((gaussianRegularProcess u sample + (H (u : ℂ)).re : ℝ) : ℂ) := by
          rw [Pi.add_apply, filteredGaussianComplexProcess_ofReal, hPath sample hs₀ u]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re]
          · simp only [Complex.add_im, Complex.ofReal_im, hReal u hu, add_zero]
        simp only [Set.mem_setOf_eq, hu, true_and, hEq, Complex.ofReal_eq_zero]
      · simp only [Set.mem_setOf_eq, hu, false_and]
    constructor
    · rw [← hRoots]
      exact hRegular.2
    · have hCard := regular_analytic_real_interval_root_card_le hRegular
      rw [hRoots] at hCard
      exact (Nat.cast_le.mpr hCard : (_ : ℝ) ≤ _).trans hMult

end KacFiniteMomentLimitSet
