import KacLimitSet2611.GaussianZeroCount

/-! The actual zero count has integrable exponentials at every nonpositive tilt.
Positive exponential moments are a separate, still unproved requirement. -/

open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem measurable_exp_gaussianZeroCount (L θ : ℝ) :
    Measurable (fun ω => Real.exp (θ * gaussianZeroCount L ω)) :=
  (measurable_const.mul (measurable_gaussianZeroCount L)).exp

theorem exp_gaussianZeroCount_le_one (L θ : ℝ) (hθ : θ ≤ 0) (ω : ℕ → ℝ) :
    Real.exp (θ * gaussianZeroCount L ω) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ (gaussianZeroCount_nonneg L ω))

theorem integrable_exp_gaussianZeroCount_nonpos (L θ : ℝ) (hθ : θ ≤ 0) :
    Integrable (fun ω => Real.exp (θ * gaussianZeroCount L ω)) gaussianCoefficientMeasure := by
  apply Integrable.of_mem_Icc 0 1 (measurable_exp_gaussianZeroCount L θ).aemeasurable
  exact Filter.Eventually.of_forall (fun ω =>
    ⟨(Real.exp_pos _).le,exp_gaussianZeroCount_le_one L θ hθ ω⟩)

theorem gaussianZeroCount_mgf_pos_nonpos (L θ : ℝ) (hθ : θ ≤ 0) :
    0 < mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ :=
  mgf_pos (integrable_exp_gaussianZeroCount_nonpos L θ hθ)

theorem gaussianZeroCount_mgf_le_one_nonpos (L θ : ℝ) (hθ : θ ≤ 0) :
    mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ ≤ 1 := by
  have h := integral_mono (integrable_exp_gaussianZeroCount_nonpos L θ hθ)
    (integrable_const (1 : ℝ)) (exp_gaussianZeroCount_le_one L θ hθ)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem gaussianZeroCount_mgf_zero (L : ℝ) :
    mgf (gaussianZeroCount L) gaussianCoefficientMeasure 0 = 1 := mgf_zero

theorem gaussianZeroCount_cgf_nonpos (L θ : ℝ) (hθ : θ ≤ 0) :
    cgf (gaussianZeroCount L) gaussianCoefficientMeasure θ ≤ 0 :=
  Real.log_nonpos (gaussianZeroCount_mgf_pos_nonpos L θ hθ).le
    (gaussianZeroCount_mgf_le_one_nonpos L θ hθ)

theorem gaussianZeroCount_mgf_of_nonpos_length {L : ℝ} (hL : L ≤ 0) (θ : ℝ) :
    mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ = 1 := by
  simp [mgf,gaussianZeroCount_of_nonpos hL]

end KacLimitSet2611
