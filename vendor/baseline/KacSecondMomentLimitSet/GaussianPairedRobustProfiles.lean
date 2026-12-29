import KacSecondMomentLimitSet.GaussianCommonRobustProfiles
import KacSecondMomentLimitSet.GaussianPairedProfileWitness

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_common_paired_robust_profile_probabilities
    {c s τ κ c₀ ρ : ℝ} (hs : 0 < s) (hTilt : deriv kacPressure s = c)
    (hJ : 0 < c*s-kacPressure s) (hJ₁ : c*s-kacPressure s < 1)
    (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ p : Bool, ∀ a : ℝ, 2 ≤ a →
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop → ∀ᶠ n : ℕ in atTop,
        ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
          (1/2 : ℝ)*Real.exp (-2*r*L) ≤ gaussianCoefficientMeasure.real E ∧
          ∀ g ∈ E, GaussianPairedProfileWitness (b n) a L (if p then c else 0) τ κ c₀ ρ g := by
  obtain ⟨r,hr,hrOne,hProfiles⟩ := gaussian_common_robust_profile_probabilities hs hTilt hJ hJ₁ hτ hκ hκ₁ hc₀ hρ
  refine ⟨r,hr,hrOne,?_⟩
  filter_upwards [hProfiles] with L hL
  intro p a ha b hb
  obtain ⟨A,hA,hProb,hGood⟩ := hL p a ha
  exact gaussian_paired_robust_profile_probability b hb hA hProb hGood

end KacSecondMomentLimitSet
