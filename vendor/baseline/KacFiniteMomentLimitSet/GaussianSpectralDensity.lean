import KacLimitSet2611.WienerHopfFourier
import KacLimitSet2611.PressureGrowth

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 Set

namespace KacFiniteMomentLimitSet

noncomputable def gaussianSpectralDensity (freq : ℝ) : ℝ := (1 / 2) * kacSpectralWeight freq

theorem gaussianSpectralDensity_positive (freq : ℝ) : 0 < gaussianSpectralDensity freq :=
  mul_pos (by norm_num) (kacSpectralWeight_pos freq)

theorem gaussianSpectralDensity_continuous : Continuous gaussianSpectralDensity :=
  continuous_const.mul continuous_kacSpectralWeight

theorem gaussianSpectralDensity_integrable : Integrable gaussianSpectralDensity :=
  integrable_kacSpectralWeight.const_mul _

theorem gaussianSpectralDensity_integral : (∫ freq : ℝ, gaussianSpectralDensity freq) = 1 := by
  unfold gaussianSpectralDensity
  rw [integral_const_mul, integral_kacSpectralWeight]
  norm_num

theorem gaussianSpectralDensity_exponential_bounds (freq : ℝ) :
    (1 / 2) * Real.exp (-(Real.pi / 2) * |freq|) ≤ gaussianSpectralDensity freq ∧
      gaussianSpectralDensity freq ≤ Real.exp (-(Real.pi / 2) * |freq|) := by
  have hAbs : |Real.pi * freq / 2| = (Real.pi / 2) * |freq| := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
    ring
  have hLower : Real.exp (-|Real.pi * freq / 2|) ≤ (Real.cosh (Real.pi * freq / 2))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.cosh_pos _) (cosh_le_exp_abs _)
  have hUpper := inv_cosh_le_exp_abs (Real.pi * freq / 2)
  rw [hAbs] at hLower hUpper
  change (1 / 2) * Real.exp (-(Real.pi / 2) * |freq|) ≤ (1 / 2) * (Real.cosh (Real.pi * freq / 2))⁻¹ ∧
    (1 / 2) * (Real.cosh (Real.pi * freq / 2))⁻¹ ≤ Real.exp (-(Real.pi / 2) * |freq|)
  simp only [neg_mul]
  constructor
  · simpa only [neg_mul] using mul_le_mul_of_nonneg_left hLower (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · have h := mul_le_mul_of_nonneg_left hUpper (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [h]

theorem gaussianSpectralDensity_weighted_exponential_integrable :
    Integrable (fun freq : ℝ => Real.exp ((Real.pi / 4) * |freq|) * gaussianSpectralDensity freq) := by
  have hExp := integrable_exp_neg_abs_mul (c := Real.pi / 4) (by positivity)
  have hContinuous : Continuous (fun freq : ℝ => Real.exp ((Real.pi / 4) * |freq|) * gaussianSpectralDensity freq) :=
    (by fun_prop : Continuous (fun freq : ℝ => Real.exp ((Real.pi / 4) * |freq|))).mul gaussianSpectralDensity_continuous
  apply hExp.mono' hContinuous.aestronglyMeasurable
  apply ae_of_all
  intro freq
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (gaussianSpectralDensity_positive _))]
  have h := mul_le_mul_of_nonneg_left (gaussianSpectralDensity_exponential_bounds freq).2 (Real.exp_pos ((Real.pi / 4) * |freq|)).le
  rw [← Real.exp_add] at h
  have hEq : (Real.pi / 4) * |freq| + -(Real.pi / 2) * |freq| = -|(Real.pi / 4) * freq| := by
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
    ring
  simpa only [hEq] using h

theorem gaussianSpectralDensity_moment_integrable (n : ℕ) :
    Integrable (fun freq : ℝ => |freq| ^ n * gaussianSpectralDensity freq) := by
  let a : ℝ := Real.pi / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hEnvelope := gaussianSpectralDensity_weighted_exponential_integrable.const_mul ((n.factorial : ℝ) / a ^ n)
  apply hEnvelope.mono' ((continuous_id.abs.pow n).mul gaussianSpectralDensity_continuous).aestronglyMeasurable
  apply ae_of_all
  intro freq
  dsimp only [Pi.mul_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (gaussianSpectralDensity_positive _).le)]
  have h := Real.pow_div_factorial_le_exp (a * |freq|) (mul_nonneg ha.le (abs_nonneg freq)) n
  rw [mul_pow, div_le_iff₀ hn] at h
  have hPoly : |freq| ^ n ≤ ((n.factorial : ℝ) / a ^ n) * Real.exp (a * |freq|) := by
    calc
      |freq| ^ n = (a ^ n * |freq| ^ n) / a ^ n := by field_simp
      _ ≤ (Real.exp (a * |freq|) * (n.factorial : ℝ)) / a ^ n :=
        div_le_div_of_nonneg_right h (pow_pos ha _).le
      _ = _ := by ring
  have hMul := mul_le_mul_of_nonneg_right hPoly (gaussianSpectralDensity_positive freq).le
  exact hMul.trans_eq (by ring)

theorem gaussianSpectralDensity_alias_lower (k : ℕ) {b freq : ℝ} (hb : 0 < b)
    (hfreq : freq ∈ Icc (-Real.pi / b) (Real.pi / b)) (l : Fin (k + 1)) :
    (1 / 2) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b)) ≤
      gaussianSpectralDensity (freq + 2 * Real.pi * (l.val : ℝ) / b) := by
  have hFreqAbs : |freq| ≤ Real.pi / b := abs_le.mpr ⟨by simpa only [neg_div] using hfreq.1, hfreq.2⟩
  have hl : (l.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ l.isLt)
  have hShift : |2 * Real.pi * (l.val : ℝ) / b| ≤ 2 * Real.pi * (k : ℝ) / b := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (l.val : ℝ) / b)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hb.le
  have hAbs : |freq + 2 * Real.pi * (l.val : ℝ) / b| ≤ (2 * (k : ℝ) + 1) * Real.pi / b := by
    have h := (abs_add_le freq (2 * Real.pi * (l.val : ℝ) / b)).trans (add_le_add hFreqAbs hShift)
    exact h.trans_eq (by ring)
  apply le_trans _ (gaussianSpectralDensity_exponential_bounds _).1
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hAbs (show (0 : ℝ) ≤ Real.pi / 2 from (div_pos Real.pi_pos (by norm_num)).le)
  convert neg_le_neg h using 1 <;> ring

end KacFiniteMomentLimitSet
