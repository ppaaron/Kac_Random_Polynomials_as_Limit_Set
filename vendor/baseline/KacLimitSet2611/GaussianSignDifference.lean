import KacLimitSet2611.GaussianCoefficientSpace

/-! Exact oriented interval integrals for differences of the real sign. -/

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators NNReal

namespace KacLimitSet2611

theorem measurable_realSign : Measurable (Real.sign : ℝ → ℝ) := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

theorem abs_realSign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

theorem abs_prod_realSign_le_one {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    |∏ i ∈ s, Real.sign (u i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_realSign_le_one _)

theorem realSign_mul_of_pos {x r : ℝ} (hr : 0 < r) : Real.sign (r*x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hr hx), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos hr hx), Real.sign_of_pos hx]

private theorem volume_ae_ne_real (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
  rw [ae_iff]
  simpa only [not_ne_iff, setOf_eq_eq_singleton] using (measure_singleton a : volume {a} = 0)

theorem integral_realSign_sub_eq_interval (c : ℝ) (q : ℝ → ℝ) :
    (∫ x : ℝ, (Real.sign (x+c) - Real.sign x)*q x) = 2 * ∫ x in -c..0, q x := by
  by_cases hc : 0 ≤ c
  · rw [intervalIntegral.integral_of_le (by linarith : -c ≤ 0), ← integral_const_mul,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [volume_ae_ne_real 0, volume_ae_ne_real (-c)] with x h0 he
    by_cases hx : x ∈ Ioc (-c) 0
    · rw [indicator_of_mem hx, Real.sign_of_pos (by linarith [hx.1] : 0 < x+c),
        Real.sign_of_neg (lt_of_le_of_ne hx.2 h0)]
      ring
    · rw [indicator_of_notMem hx]
      by_cases hp : 0 < x
      · simp [Real.sign_of_pos hp, Real.sign_of_pos (add_pos_of_pos_of_nonneg hp hc)]
      · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) h0
        have hxc : x ≤ -c := le_of_not_gt (fun hh => hx ⟨hh,hn.le⟩)
        have hlt := lt_of_le_of_ne hxc he
        simp [Real.sign_of_neg hn, Real.sign_of_neg (by linarith : x+c < 0)]
  · have hneg : c < 0 := lt_of_not_ge hc
    rw [intervalIntegral.integral_of_ge (by linarith : 0 ≤ -c), mul_neg, ← neg_mul,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [volume_ae_ne_real 0, volume_ae_ne_real (-c)] with x h0 he
    by_cases hx : x ∈ Ioc 0 (-c)
    · have hlt := lt_of_le_of_ne hx.2 he
      rw [indicator_of_mem hx, Real.sign_of_neg (by linarith : x+c < 0), Real.sign_of_pos hx.1]
      ring
    · rw [indicator_of_notMem hx]
      by_cases hn : x < 0
      · simp [Real.sign_of_neg hn, Real.sign_of_neg (add_neg hn hneg)]
      · have hp : 0 < x := lt_of_le_of_ne (le_of_not_gt hn) h0.symm
        have hxc : -c < x := lt_of_not_ge (fun hh => hx ⟨hp,hh⟩)
        simp [Real.sign_of_pos hp, Real.sign_of_pos (by linarith : 0 < x+c)]

theorem integral_realSign_sub_eq_unit_interval (c : ℝ) (q : ℝ → ℝ) :
    (∫ x : ℝ, (Real.sign (x+c) - Real.sign x)*q x) =
      (2*c) * ∫ r in (0:ℝ)..1, q (-c*r) := by
  have he : (-c) * (∫ r in (0:ℝ)..1, q (-c*r)) = ∫ x in (0:ℝ)..(-c), q x := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := (1:ℝ)) q (-c))
  rw [integral_realSign_sub_eq_interval, intervalIntegral.integral_symm, ← he]
  ring

theorem standardGaussianPDFReal_formula (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-x^2/2) := by
  norm_num [gaussianPDFReal]

theorem standardGaussianPDFReal_at_zero :
    gaussianPDFReal 0 1 0 = (Real.sqrt (2*Real.pi))⁻¹ := by
  rw [standardGaussianPDFReal_formula]
  have hz : Real.exp (-(0:ℝ)^2/2) = 1 := by norm_num
  rw [hz,mul_one]

theorem continuous_standardGaussianPDFReal : Continuous (gaussianPDFReal 0 1) := by
  rw [show gaussianPDFReal 0 1 = fun x => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-x^2/2) from
    funext standardGaussianPDFReal_formula]
  fun_prop

theorem standardGaussianPDFReal_le_at_zero (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
  rw [standardGaussianPDFReal_formula x, standardGaussianPDFReal_at_zero]
  have he : Real.exp (-x^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (Real.sqrt (2*Real.pi))⁻¹)

theorem integral_standardGaussian_sign_sub (c : ℝ) (q : ℝ → ℝ) :
    (∫ x : ℝ, (Real.sign (x+c) - Real.sign x)*q x ∂gaussianReal 0 1) =
      (2*c) * ∫ r in (0:ℝ)..1, gaussianPDFReal 0 1 (-c*r) * q (-c*r) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • ((Real.sign (x+c) - Real.sign x)*q x) =
      (Real.sign (x+c) - Real.sign x)*(gaussianPDFReal 0 1 x*q x) := by
    rw [smul_eq_mul]
    ring
  simp_rw [he]
  exact integral_realSign_sub_eq_unit_interval c (fun x => gaussianPDFReal 0 1 x * q x)

end KacLimitSet2611
