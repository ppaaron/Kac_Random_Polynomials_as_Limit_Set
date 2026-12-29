import KacFiniteMomentLimitSet.GaussianDegreeUniformTail
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_sublinear_window_tail
    (a b : ℕ → ℝ) (hLength : Tendsto (fun j => b j - a j) atTop atTop)
    (hRatio : Tendsto (fun j => (b j - a j) / dyadicLogScale j) atTop (𝓝 0))
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℤ,
      gaussianBilateralMeasure.real {G | ρ * dyadicLogScale j ≤
        (gaussianDegreeIntervalZeroCount n (a j) (b j) G : ℝ)} ≤
          Real.exp (-(D * dyadicLogScale j)) := by
  let θ := (D + 1) / ρ
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let C := |kacPressure θ| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hPressure := (tendsto_order.mp (tendsto_gaussianZeroCount_cgf_positive θ hθ.le)).2
    C (by dsimp only [C]; linarith only [le_abs_self (kacPressure θ)])
  have hSmall : ∀ᶠ j : ℕ in atTop, C * (b j - a j) ≤ dyadicLogScale j := by
    filter_upwards [(hRatio.const_mul C).eventually (eventually_le_nhds
      (by simp : C * (0 : ℝ) < 1)), dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))]
      with j hj hT
    have hj' : C * (b j - a j) / dyadicLogScale j ≤ 1 := by
      simpa only [mul_div_assoc] using hj
    have h := (div_le_iff₀ hT).mp hj'
    simpa only [one_mul] using h
  filter_upwards [hLength.eventually hPressure, hLength.eventually (eventually_gt_atTop (0 : ℝ)),
    hSmall] with j hPress hLen hSmall
  intro n
  have hab : a j < b j := sub_pos.mp hLen
  have hLaw := gaussianDegreeIntervalZeroCount_identDistrib_length n hab
  have hCgf : cgf (fun G => (gaussianDegreeIntervalZeroCount n (a j) (b j) G : ℝ))
      gaussianBilateralMeasure θ = cgf (gaussianZeroCount (b j - a j)) gaussianCoefficientMeasure θ := by
    rw [cgf, mgf_congr_identDistrib hLaw, cgf]
  refine (measure_ge_le_exp_cgf _ hθ.le (integrable_exp_gaussianDegreeIntervalZeroCount n hab θ)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [hCgf]
  have hBound := (div_lt_iff₀ hLen).mp hPress
  have hRate : θ * ρ = D + 1 := by dsimp only [θ]; field_simp
  have hRateT : θ * (ρ * dyadicLogScale j) = (D + 1) * dyadicLogScale j := by
    rw [← mul_assoc, hRate]
  linarith only [hBound, hSmall, hRateT]

end KacFiniteMomentLimitSet
