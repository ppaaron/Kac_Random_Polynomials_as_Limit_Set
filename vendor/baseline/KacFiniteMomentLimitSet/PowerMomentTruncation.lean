import KacFiniteMomentLimitSet.SparseOutliers

set_option autoImplicit false

/-! Quantitative power-tail integrals used in the truncation mean and
variance estimates of the common Gaussian representation. -/

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem lower_power_tail_pointwise {p r B x : ℝ}
    (hB : 0 < B) (hrp : r ≤ p) (hx : B < |x|) :
    |x| ^ r ≤ B ^ (r - p) * |x| ^ p := by
  have hx₀ : 0 < |x| := hB.trans hx
  calc
    _ = |x| ^ (r - p) * |x| ^ p := by rw [← Real.rpow_add hx₀]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hB hx.le (sub_nonpos.mpr hrp))
      (Real.rpow_nonneg (abs_nonneg x) p)

theorem integral_power_tail_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p r B : ℝ}
    (hB : 0 < B) (hr : 0 ≤ r) (hrp : r ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    (∫ x : ℝ in {x | B < |x|}, |x| ^ r ∂ν) ≤
      B ^ (r - p) * (∫ x : ℝ, |x| ^ p ∂ν) := by
  let E := {x : ℝ | B < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hR : Integrable (fun x : ℝ => |x| ^ r) ν := by
    rcases hr.eq_or_lt with h | h
    · rw [← h]
      simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) ν)
    · exact KacLimitSet2611.integrable_abs_rpow_of_le measurable_id h hrp hM
  have hPoint : ∀ x : ℝ, E.indicator (fun x => |x| ^ r) x ≤ B ^ (r - p) * |x| ^ p := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact lower_power_tail_pointwise hB hrp hx
    · rw [Set.indicator_of_notMem hx]
      positivity
  rw [← integral_indicator hE, ← integral_const_mul]
  exact integral_mono (hR.indicator hE) (hM.const_mul _) hPoint

theorem integral_abs_tail_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 0 < B) (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    (∫ x : ℝ in {x | B < |x|}, |x| ∂ν) ≤
      B ^ (1 - p) * (∫ x : ℝ, |x| ^ p ∂ν) := by
  simpa only [Real.rpow_one] using integral_power_tail_le hB (by norm_num : (0 : ℝ) ≤ 1) hp hM

theorem abs_integral_tail_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 0 < B) (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    |∫ x : ℝ in {x | B < |x|}, x ∂ν| ≤
      B ^ (1 - p) * (∫ x : ℝ, |x| ^ p ∂ν) := by
  have h := norm_integral_le_integral_norm (μ := ν.restrict {x | B < |x|}) (fun x : ℝ => x)
  simp only [Real.norm_eq_abs] at h
  exact h.trans (integral_abs_tail_le hB hp hM)

theorem integral_second_tail_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 0 < B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    (∫ x : ℝ in {x | B < |x|}, x ^ 2 ∂ν) ≤
      B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν) := by
  simpa only [Real.rpow_two, sq_abs] using integral_power_tail_le hB (by norm_num : (0 : ℝ) ≤ 2) hp hM

theorem truncated_raw_mean_eq_neg_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) :
    (∫ x : ℝ in {x | |x| ≤ B}, x ∂ν) = -(∫ x : ℝ in {x | B < |x|}, x ∂ν) := by
  have hNorm : Integrable (fun x : ℝ => |x|) ν := by
    simpa only [Real.rpow_one] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 1) hp hM
  have hId : Integrable (fun x : ℝ => x) ν :=
    (integrable_norm_iff measurable_id.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using hNorm)
  have hS : MeasurableSet {x : ℝ | |x| ≤ B} := measurableSet_le measurable_id.abs measurable_const
  have hEq := integral_add_compl hS hId
  have hCompl : {x : ℝ | |x| ≤ B}ᶜ = {x | B < |x|} := by ext x; simp
  rw [hCompl, hMean] at hEq
  linarith

theorem truncated_raw_mean_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 0 < B) (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) :
    |∫ x : ℝ in {x | |x| ≤ B}, x ∂ν| ≤
      B ^ (1 - p) * (∫ x : ℝ, |x| ^ p ∂ν) := by
  rw [truncated_raw_mean_eq_neg_tail hp hM hMean, abs_neg]
  exact abs_integral_tail_le hB hp hM

end KacFiniteMomentLimitSet
