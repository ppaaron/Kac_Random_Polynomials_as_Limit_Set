import KacLimitSet2611.GaussianPositivePressure

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_degree_full_interval_exponential_tail {c : ℝ}
    (hc : kacCriticalLevel < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℤ,
      gaussianBilateralMeasure.real {G | c * T ≤
        (gaussianDegreeIntervalZeroCount n (-T / 2) (T / 2) G : ℝ)} ≤
          Real.exp (-(1 + δ) * T) := by
  obtain ⟨θ, hθ, hGap⟩ := positive_tilt_of_one_lt_kacUpperRate
    (one_lt_kacUpperRate_of_critical_lt hc)
  let δ := (c * θ - kacPressure θ - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hGap]
  refine ⟨δ, hδ, ?_⟩
  have hPressure := (tendsto_order.mp (tendsto_gaussianZeroCount_cgf_positive θ hθ.le)).2
    (kacPressure θ + δ) (by linarith only [hδ])
  filter_upwards [hPressure, eventually_gt_atTop (0 : ℝ)] with T hPressure hT
  intro n
  have hI : -T / 2 < T / 2 := by linarith only [hT]
  have hLaw := gaussianDegreeIntervalZeroCount_identDistrib_length n hI
  have hLength : T / 2 - -T / 2 = T := by ring
  have hCgf : cgf (fun G => (gaussianDegreeIntervalZeroCount n (-T / 2) (T / 2) G : ℝ))
      gaussianBilateralMeasure θ = cgf (gaussianZeroCount T) gaussianCoefficientMeasure θ := by
    rw [cgf, mgf_congr_identDistrib hLaw, hLength, cgf]
  calc
    _ ≤ Real.exp (-θ * (c * T) +
        cgf (fun G => (gaussianDegreeIntervalZeroCount n (-T / 2) (T / 2) G : ℝ))
          gaussianBilateralMeasure θ) :=
      measure_ge_le_exp_cgf _ hθ.le (integrable_exp_gaussianDegreeIntervalZeroCount n hI θ)
    _ ≤ Real.exp (-(1 + δ) * T) := by
      apply Real.exp_le_exp.mpr
      rw [hCgf]
      have hBound := (div_lt_iff₀ hT).mp hPressure
      have hEq : c * θ - kacPressure θ - δ = 1 + δ := by dsimp only [δ]; ring
      calc
        _ ≤ -θ * (c * T) + (kacPressure θ + δ) * T := by linarith only [hBound]
        _ = -(c * θ - kacPressure θ - δ) * T := by ring
        _ = _ := by rw [hEq]

end KacFiniteMomentLimitSet
