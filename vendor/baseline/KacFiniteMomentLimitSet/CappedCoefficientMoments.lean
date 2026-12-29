import KacFiniteMomentLimitSet.StandardizedTruncation

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem square_setIntegral_le_measure_mul_square_integral
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {E : Set ℝ} (hE : MeasurableSet E)
    (hId : Integrable (fun x : ℝ => x) ν) (hSq : Integrable (fun x : ℝ => x ^ 2) ν) :
    (∫ x : ℝ in E, x ∂ν) ^ 2 ≤ ν.real E * ∫ x : ℝ in E, x ^ 2 ∂ν := by
  let m := ∫ x : ℝ in E, x ∂ν
  let q := ν.real E
  let v := ∫ x : ℝ in E, x ^ 2 ∂ν
  by_cases hq : q = 0
  · have hNull : ν E = 0 := ((ENNReal.toReal_eq_zero_iff (ν E)).mp hq).resolve_right (measure_ne_top _ _)
    have hm : m = 0 := by simp only [m, Measure.restrict_eq_zero.mpr hNull, integral_zero_measure]
    change m ^ 2 ≤ q * v
    rw [hm, hq]
    norm_num
  · have hqPos : 0 < q := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq)
    let c := m / q
    have hIdE := hId.restrict (s := E)
    have hSqE := hSq.restrict (s := E)
    have hEq : (∫ x : ℝ in E, (x - c) ^ 2 ∂ν) = v - 2 * c * m + c ^ 2 * q := by
      simp_rw [show ∀ x : ℝ, (x - c) ^ 2 = x ^ 2 - (2 * c) * x + c ^ 2 by intro x; ring]
      have hAdd := integral_add (hSqE.sub (hIdE.const_mul (2 * c))) (integrable_const (c ^ 2))
      simp only [Pi.sub_apply] at hAdd
      rw [hAdd,
        integral_sub hSqE (hIdE.const_mul _), integral_const_mul, integral_const]
      simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
      change v - 2 * c * m + q * c ^ 2 = _
      ring
    have hNonneg : 0 ≤ (v - 2 * c * m + c ^ 2 * q) * q := by
      rw [← hEq]
      exact mul_nonneg (integral_nonneg (fun x => sq_nonneg (x - c))) hqPos.le
    have hAlgebra : (v - 2 * c * m + c ^ 2 * q) * q = v * q - m ^ 2 := by
      dsimp only [c]
      field_simp
      <;> ring
    rw [hAlgebra] at hNonneg
    change m ^ 2 ≤ q * v
    linarith only [hNonneg]

theorem capped_second_moment_le_two
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hSq : Integrable (fun x : ℝ => x ^ 2) ν) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) ≤ 1)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    (∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) ≤ 2 := by
  have hRestrict : (∫ x : ℝ in truncationSet B, x ^ 2 ∂ν) ≤ 1 := by
    rw [← integral_indicator (truncationSet_measurable B)]
    apply le_trans (integral_mono (hSq.indicator (truncationSet_measurable B)) hSq (fun x => ?_)) hSecond
    by_cases hx : x ∈ truncationSet B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact sq_nonneg x
  rw [smallCoefficientLaw_integral]
  have h := mul_le_mul (truncation_inverse_mass_le_two hMass) hRestrict
    (integral_nonneg (fun x => sq_nonneg x)) (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mul_one] using h

theorem capped_mean_square_le_four_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hId : Integrable (fun x : ℝ => x) ν) (hSq : Integrable (fun x : ℝ => x ^ 2) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) ≤ 1)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    truncationMean ν B ^ 2 ≤ 4 * ν.real {x : ℝ | B < |x|} := by
  let E := {x : ℝ | B < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hTail : (∫ x : ℝ in E, x ^ 2 ∂ν) ≤ 1 := by
    rw [← integral_indicator hE]
    apply le_trans (integral_mono (hSq.indicator hE) hSq (fun x => ?_)) hSecond
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact sq_nonneg x
  have hCS := square_setIntegral_le_measure_mul_square_integral hE hId hSq
  have hCS' : (∫ x : ℝ in E, x ∂ν) ^ 2 ≤ ν.real E :=
    hCS.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hTail measureReal_nonneg)
  have hSplit := integral_add_compl (truncationSet_measurable B) hId
  have hCompl : (truncationSet B)ᶜ = E := by ext x; simp [truncationSet, E]
  rw [hCompl, hMean] at hSplit
  have hRaw : (∫ x : ℝ in truncationSet B, x ∂ν) = -(∫ x : ℝ in E, x ∂ν) := by linarith only [hSplit]
  rw [truncationMean, smallCoefficientLaw_integral, hRaw, mul_pow, neg_sq]
  have hInvSq : (ν.real (truncationSet B))⁻¹ ^ 2 ≤ (4 : ℝ) := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr measureReal_nonneg) (truncation_inverse_mass_le_two hMass) 2
    norm_num at h
    simpa only [inv_pow] using h
  exact mul_le_mul hInvSq hCS' (sq_nonneg _) (by norm_num)

theorem capped_centered_variance_le_two
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) ≤ 1) (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    truncationVariance ν B ≤ 2 := by
  have hSq : Integrable (fun x : ℝ => x ^ 2) ν := by
    simpa only [Real.rpow_two, sq_abs] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 2) hp hM
  rw [truncationVariance_eq_second_sub_mean_sq hp hM hMass]
  linarith only [capped_second_moment_le_two hSq hSecond hMass, sq_nonneg (truncationMean ν B)]

end KacFiniteMomentLimitSet
