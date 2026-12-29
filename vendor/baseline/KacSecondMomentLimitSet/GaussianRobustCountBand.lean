import KacSecondMomentLimitSet.GaussianCountBand
import KacFiniteMomentLimitSet.GaussianSmallAnalyticComparison

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_robust_count_band {κ ε c₀ ρ : ℝ}
    (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hε : 0 < ε) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a b lo hi : ℝ, 2 ≤ a → a ≤ b → b-a ≤ T →
      ∃ A : Set (ℕ → ℝ), MeasurableSet A ∧
        gaussianCoefficientMeasure.real (gaussianCountBand a b lo hi T) - 5*Real.exp (-D*T) ≤ gaussianCoefficientMeasure.real A ∧
        ∀ g ∈ A, ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b ρ) →
          (∀ z ∈ closedRealTube a b ρ, ‖H z‖ ≤ Real.exp (-c₀*T^κ)) →
          (∀ u ∈ Icc a b, (H (u : ℂ)).im = 0) →
          {u | u ∈ Icc a b ∧ gaussianRegularProcess u g + (H (u : ℂ)).re = 0}.Finite ∧
          (lo-ε)*T ≤ ({u | u ∈ Icc a b ∧ gaussianRegularProcess u g + (H (u : ℂ)).re = 0}.ncard : ℝ) ∧
          ({u | u ∈ Icc a b ∧ gaussianRegularProcess u g + (H (u : ℂ)).re = 0}.ncard : ℝ) ≤ (hi+ε)*T := by
  classical
  filter_upwards [gaussian_small_analytic_comparison hκ hκ₁ hε hc₀ hρ D] with T hCompare
  intro a b lo hi ha hab hLength
  obtain ⟨E,hE,hProb,hGood⟩ := hCompare a b ha hab hLength
  let B := gaussianCountBand a b lo hi T
  refine ⟨B \ E, (measurableSet_gaussianCountBand a b lo hi T).diff hE, ?_, ?_⟩
  · have hCover : B ⊆ (B \ E) ∪ E := by
      intro g hg
      by_cases he : g ∈ E
      · exact Or.inr he
      · exact Or.inl ⟨hg,he⟩
    have h := (measureReal_mono (μ := gaussianCoefficientMeasure) hCover).trans (measureReal_union_le _ _)
    dsimp only [B] at h
    linarith
  · intro g hg H hH hBound hReal
    have hBand : lo*T ≤ (gaussianIntervalZeroCount a b g : ℝ) ∧ (gaussianIntervalZeroCount a b g : ℝ) ≤ hi*T := hg.1
    obtain ⟨hFinite,hAbs⟩ := hGood g hg.2 H hH hBound hReal
    change |(gaussianIntervalZeroCount a b g : ℝ) -
      ({u | u ∈ Icc a b ∧ gaussianRegularProcess u g + (H (u : ℂ)).re = 0}.ncard : ℝ)| ≤ ε*T at hAbs
    have hBoth := abs_le.mp hAbs
    exact ⟨hFinite, by nlinarith only [hBand.1,hBoth.2], by nlinarith only [hBand.2,hBoth.1]⟩

end KacSecondMomentLimitSet
