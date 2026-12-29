import KacLimitSet2611.GaussianDegreePressureUpper

/-! A polynomial upper bound for the ratio to the scalar determinant suffices
for the critical upper inequality on the bilateral family. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem gaussianZeroCount_eventually_cgf_upper_of_polynomial_envelope (θ : ℝ)
    (C : ℝ) (hC : 0 < C) (d : ℕ)
    (he : ∀ᶠ L : ℝ in atTop, (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 ≤
      whFredholmKernelSeries L (Real.exp (2*θ)-1) * (C*(1+L)^d))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, cgf (gaussianZeroCount L) gaussianCoefficientMeasure θ / L <
      kacPressure θ+ε := by
  have ht₁ := whLogDet_pressure (Real.exp (2*θ)-1) (by linarith [Real.exp_pos (2*θ)])
  rw [whSymbolLogIntegral_tilt] at ht₁
  have ht₂ : Tendsto (fun L : ℝ => (Real.log C+d*Real.log (1+L))/L) atTop (𝓝 0) := by
    have h := tendsto_logPolynomialCorrection (C-1) d
    have heq : (1:ℝ)+(C-1)=C := by ring
    simpa only [heq] using h
  have hu := (ht₁.add ht₂).eventually
    (eventually_lt_nhds (show 2*kacPressure θ+0 < 2*(kacPressure θ+ε) by linarith))
  filter_upwards [he,hu,eventually_gt_atTop (0:ℝ)] with L hL hU hpos
  have hmgf := gaussianZeroCount_mgf_pos L θ
  have hdet := whFredholmKernelSeries_tilt_pos L θ hpos.le
  have hlog := Real.log_le_log (sq_pos_of_pos hmgf) hL
  rw [Real.log_pow, Real.log_mul hdet.ne' (by positivity),
    Real.log_mul hC.ne' (by positivity), Real.log_pow] at hlog
  have h := div_le_div_of_nonneg_right hlog hpos.le
  rw [mul_div_assoc, add_div] at h
  unfold cgf
  linarith

theorem gaussianDegreeExterior_ae_limsup_le_critical_of_polynomial_envelope
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < b n)
    (hb : Tendsto (fun n => (2*b n)/Real.log n) atTop (𝓝 1))
    (he : ∀ θ : ℝ, 0 < θ → ∃ C > (0:ℝ), ∃ d : ℕ,
      ∀ᶠ L : ℝ in atTop, (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 ≤
        whFredholmKernelSeries L (Real.exp (2*θ)-1) * (C*(1+L)^d)) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      limsup (fun n : ℕ => (gaussianDegreeExteriorZeroCount n (a n) (b n) ω : ℝ) / Real.log n)
        atTop ≤ kacCriticalLevel := by
  apply gaussianDegreeExterior_ae_limsup_le_critical_of_pressure a b hab hb
  intro θ hθ ε hε
  obtain ⟨C,hC,d,h⟩ := he θ hθ
  exact gaussianZeroCount_eventually_cgf_upper_of_polynomial_envelope θ C hC d h ε hε

end KacLimitSet2611
