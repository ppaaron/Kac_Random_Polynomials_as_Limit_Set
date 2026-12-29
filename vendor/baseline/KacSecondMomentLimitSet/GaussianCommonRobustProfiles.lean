import KacSecondMomentLimitSet.GaussianRobustProfile

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_common_robust_profile_probabilities
    {c s τ κ c₀ ρ : ℝ} (hs : 0 < s) (hTilt : deriv kacPressure s = c)
    (hJ : 0 < c*s-kacPressure s) (hJ₁ : c*s-kacPressure s < 1)
    (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ p : Bool, ∀ a : ℝ, 2 ≤ a →
      ∃ A : Set (ℕ → ℝ), MeasurableSet A ∧ Real.exp (-r*L) ≤ gaussianCoefficientMeasure.real A ∧
        ∀ g ∈ A, GaussianRobustProfile a L (if p then c else 0) τ κ c₀ ρ g := by
  obtain ⟨r₀,hr₀,hr₀₁,hZero⟩ := gaussian_robust_zero_profile_probability hτ hκ hκ₁ hc₀ hρ
  obtain ⟨r₁,hr₁,hr₁₁,hHigh⟩ := gaussian_robust_high_profile_probability hs hTilt hJ hJ₁ hτ hκ hκ₁ hc₀ hρ
  let r := max r₀ r₁
  have hr : 0 < r := hr₀.trans_le (le_max_left _ _)
  have hrOne : r < 1 := max_lt hr₀₁ hr₁₁
  refine ⟨r,hr,hrOne,?_⟩
  filter_upwards [hZero,hHigh,eventually_ge_atTop (0 : ℝ)] with L hZero hHigh hL
  intro p a ha
  cases p with
  | false =>
    obtain ⟨A,hA,hP,hGood⟩ := hZero a ha
    refine ⟨A,hA,?_,hGood⟩
    have hRate : -r*L ≤ -r₀*L := by
      have h := mul_le_mul_of_nonneg_right (le_max_left r₀ r₁) hL
      change r₀*L ≤ r*L at h
      linarith
    exact (Real.exp_le_exp.mpr hRate).trans hP
  | true =>
    obtain ⟨A,hA,hP,hGood⟩ := hHigh a ha
    refine ⟨A,hA,?_,hGood⟩
    have hRate : -r*L ≤ -r₁*L := by
      have h := mul_le_mul_of_nonneg_right (le_max_right r₀ r₁) hL
      change r₁*L ≤ r*L at h
      linarith
    exact (Real.exp_le_exp.mpr hRate).trans hP

end KacSecondMomentLimitSet
