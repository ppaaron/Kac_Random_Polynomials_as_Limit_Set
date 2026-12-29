import KacFiniteMomentLimitSet.FilteredLocalCellCaps
import KacFiniteMomentLimitSet.GaussianOneFilter
import KacFiniteMomentLimitSet.MeasurableAeException

set_option autoImplicit false

open MeasureTheory Set Filter KacLimitSet2611 Polynomial
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_real_cell_uniform_caps {rH : ℝ} (hrH : 0 < rH) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ ∀ κ c₀ G : ℝ, 3 / 4 < κ → 0 < c₀ → 0 < G → ∀ D : ℝ,
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ a : Fin N → ℝ, (∀ i, 2 ≤ a i) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ i : Fin N, ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube (a i) (a i + L) rH) →
          (∀ z ∈ closedRealTube (a i) (a i + L) rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc (a i) (a i + L), (H (u : ℂ)).im = 0) →
          {u | u ∈ Icc (a i) (a i + L) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.Finite ∧
            {u | u ∈ Icc (a i) (a i + L) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard ≤
              localRootThreshold T := by
  classical
  obtain ⟨E₀, hE₀, hNull, hPath⟩ := measurable_exception_of_ae filteredGaussianProcess_one_ae_path
  have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by
    change (gaussianCoefficientMeasure E₀).toReal = 0
    rw [hNull, ENNReal.toReal_zero]
  obtain ⟨L, hL, hL₁, hCaps⟩ := filtered_gaussian_cell_uniform_caps 0 hrH
  refine ⟨L, hL, hL₁, ?_⟩
  intro κ c₀ G hκ hc₀ hG D
  filter_upwards [hCaps κ c₀ G hκ hc₀ hG D] with T hCaps
  intro N hN a ha
  obtain ⟨E, hE, hProb, hEvent⟩ := hCaps N hN 1 one_ne_zero (by simp) a ha
  refine ⟨E ∪ E₀, hE.union hE₀, ?_, ?_⟩
  · exact (measureReal_union_le E E₀).trans (by simpa only [hNullReal, add_zero] using hProb)
  · intro sample hSample i H hH hBound hReal
    have hs : sample ∉ E := fun h => hSample (Or.inl h)
    have hs₀ : sample ∉ E₀ := fun h => hSample (Or.inr h)
    obtain ⟨hRegular, hMult⟩ := hEvent sample hs i H hH hBound
    have hRoots : {u | u ∈ Icc (a i) (a i + L) ∧
        (filteredGaussianComplexProcess 1 sample + H) (u : ℂ) = 0} =
          {u | u ∈ Icc (a i) (a i + L) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0} := by
      ext u
      by_cases hu : u ∈ Icc (a i) (a i + L)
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
      exact Nat.le_of_lt (Nat.cast_lt.mp ((Nat.cast_le.mpr hCard : (_ : ℝ) ≤ _).trans_lt hMult))

end KacFiniteMomentLimitSet
