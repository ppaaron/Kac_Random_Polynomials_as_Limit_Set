import KacSecondMomentLimitSet.GaussianSpatialReferencePair
import KacSecondMomentLimitSet.GaussianRobustProfile

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

def GaussianPairedProfileWitness (b a L c τ κ c₀ ρ : ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ g₁ g₂ : ℕ → ℝ, GaussianRobustProfile a L c τ κ c₀ ρ g₁ ∧
    GaussianRobustProfile a L c τ κ c₀ ρ g₂ ∧
    (∀ u : ℝ, gaussianRegularProcess (u+b) g = gaussianRegularProcess u g₁) ∧
    (∀ u : ℝ, gaussianRegularProcess (-b-u) g = gaussianRegularProcess u g₂)

theorem gaussian_paired_robust_profile_probability
    (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) {a L c τ κ c₀ ρ r : ℝ}
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hProb : Real.exp (-r*L) ≤ gaussianCoefficientMeasure.real A)
    (hGood : ∀ g ∈ A, GaussianRobustProfile a L c τ κ c₀ ρ g) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      (1/2 : ℝ)*Real.exp (-2*r*L) ≤ gaussianCoefficientMeasure.real E ∧
      ∀ g ∈ E, GaussianPairedProfileWitness (b n) a L c τ κ c₀ ρ g := by
  obtain ⟨E,hE,hLimit,hLift⟩ := gaussian_spatial_reference_pair_probability b hb hA hA
  have hLower : Real.exp (-2*r*L) ≤ gaussianCoefficientMeasure.real A*gaussianCoefficientMeasure.real A := by
    calc
      _ = Real.exp (-r*L)*Real.exp (-r*L) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hProb hProb (Real.exp_pos _).le measureReal_nonneg
  have hHalf : (1/2 : ℝ)*Real.exp (-2*r*L) < gaussianCoefficientMeasure.real A*gaussianCoefficientMeasure.real A := by
    have hp := Real.exp_pos (-2*r*L)
    linarith
  filter_upwards [hLimit.eventually (eventually_gt_nhds hHalf)] with n hn
  refine ⟨E n,hE n,hn.le,?_⟩
  intro g hg
  obtain ⟨g₁,hg₁,g₂,hg₂,hEq₁,hEq₂⟩ := hLift n g hg
  exact ⟨g₁,g₂,hGood g₁ hg₁,hGood g₂ hg₂,hEq₁,hEq₂⟩

end KacSecondMomentLimitSet
