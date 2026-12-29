import KacLimitSet2611.NonconstantMagnitude

/-! Actual means and covariance entries of the paired Lindley increment.
This verifies moment hypotheses, without claiming a recurrence theorem. -/

open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

def pairedNoise (σ x y : ℝ) : ℝ × ℝ := (-(σ * x) - σ * y, -(σ * x) + σ * y)

theorem integral_linear_combination_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0) (a b : ℝ) :
    (∫ ω, (a * X ω + b * Y ω) ∂μ) = 0 := by
  rw [integral_add (hX.const_mul a) (hY.const_mul b), integral_const_mul,
    integral_const_mul, hmX, hmY]
  simp

theorem covariance_linear_combinations {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hind : IndepFun X Y μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0)
    (hsX : (∫ ω, (X ω)^2 ∂μ) = 1) (hsY : (∫ ω, (Y ω)^2 ∂μ) = 1)
    (a b c d : ℝ) :
    covariance (fun ω => a * X ω + b * Y ω) (fun ω => c * X ω + d * Y ω) μ = a*c + b*d := by
  have hxx : covariance X X μ = 1 := by
    rw [covariance_self hX.aemeasurable, variance_of_integral_eq_zero hX.aemeasurable hmX, hsX]
  have hyy : covariance Y Y μ = 1 := by
    rw [covariance_self hY.aemeasurable, variance_of_integral_eq_zero hY.aemeasurable hmY, hsY]
  have hxy := hind.covariance_eq_zero hX hY
  have hyx := hind.symm.covariance_eq_zero hY hX
  change covariance ((fun ω => a * X ω) + (fun ω => b * Y ω))
    ((fun ω => c * X ω) + (fun ω => d * Y ω)) μ = _
  rw [covariance_add_left (hX.const_mul a) (hY.const_mul b) ((hX.const_mul c).add (hY.const_mul d)),
    covariance_add_right (hX.const_mul a) (hX.const_mul c) (hY.const_mul d),
    covariance_add_right (hY.const_mul b) (hX.const_mul c) (hY.const_mul d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hxx, hyy, hxy, hyx,
    mul_one, mul_zero, add_zero, zero_add]
  ring

/-- The two means vanish and the covariance matrix is exactly 2*I. -/
theorem pairedNoise_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {σ : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0)
    (hsX : (∫ ω, (X ω)^2 ∂μ) = 1) (hsY : (∫ ω, (Y ω)^2 ∂μ) = 1)
    (hσ : σ = -1 ∨ σ = 1) :
    (∫ ω, (pairedNoise σ (X ω) (Y ω)).1 ∂μ) = 0 ∧
    (∫ ω, (pairedNoise σ (X ω) (Y ω)).2 ∂μ) = 0 ∧
    covariance (fun ω => (pairedNoise σ (X ω) (Y ω)).1)
      (fun ω => (pairedNoise σ (X ω) (Y ω)).1) μ = 2 ∧
    covariance (fun ω => (pairedNoise σ (X ω) (Y ω)).2)
      (fun ω => (pairedNoise σ (X ω) (Y ω)).2) μ = 2 ∧
    covariance (fun ω => (pairedNoise σ (X ω) (Y ω)).1)
      (fun ω => (pairedNoise σ (X ω) (Y ω)).2) μ = 0 := by
  have hL2X := memLp_two_of_second_moment_one hX hsX
  have hL2Y := memLp_two_of_second_moment_one hY hsY
  have hsq : σ^2 = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hm := integral_linear_combination_zero (hL2X.integrable (by norm_num))
    (hL2Y.integrable (by norm_num)) hmX hmY
  have hc := covariance_linear_combinations hL2X hL2Y hind hmX hmY hsX hsY
  simp only [pairedNoise, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [neg_mul] using hm (-σ) (-σ)
  · simpa only [neg_mul] using hm (-σ) σ
  · have h := hc (-σ) (-σ) (-σ) (-σ)
    simp only [neg_mul] at h
    nlinarith
  · have h := hc (-σ) σ (-σ) σ
    simp only [neg_mul] at h
    nlinarith
  · have h := hc (-σ) (-σ) (-σ) σ
    simp only [neg_mul] at h
    nlinarith

end KacLimitSet2611
