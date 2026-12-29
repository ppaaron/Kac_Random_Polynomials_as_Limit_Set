import KacFiniteMomentLimitSet.ConditionalTruncation

set_option autoImplicit false

/-! Centered variance and power-moment estimates for the filled conditional
law. All constants depend on the original power moment, not on the cutoff. -/

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem conditional_id_integrable
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    Integrable (fun x : ℝ => x) (smallCoefficientLaw ν B) := by
  have hAbs : Integrable (fun x : ℝ => |x|) ν := by
    simpa only [Real.rpow_one] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 1) hp hM
  apply smallCoefficientLaw_integrable (truncation_mass_ne_zero hMass)
  exact (integrable_norm_iff measurable_id.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using hAbs)

theorem conditional_square_integrable
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    Integrable (fun x : ℝ => x ^ 2) (smallCoefficientLaw ν B) := by
  apply smallCoefficientLaw_integrable (truncation_mass_ne_zero hMass)
  simpa only [Real.rpow_two, sq_abs] using KacLimitSet2611.integrable_abs_rpow_of_le
    measurable_id (by norm_num : (0 : ℝ) < 2) hp hM

noncomputable def truncationVariance (ν : Measure ℝ) (B : ℝ) : ℝ :=
  ∫ x : ℝ, (x - truncationMean ν B) ^ 2 ∂smallCoefficientLaw ν B

theorem truncationVariance_nonneg (ν : Measure ℝ) (B : ℝ) : 0 ≤ truncationVariance ν B :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem truncationVariance_eq_second_sub_mean_sq
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    truncationVariance ν B = (∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) - (truncationMean ν B) ^ 2 := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  have hI := conditional_id_integrable (by linarith : 1 ≤ p) hM hMass
  have hI₂ := conditional_square_integrable hp hM hMass
  unfold truncationVariance
  simp_rw [show ∀ x : ℝ, (x - truncationMean ν B) ^ 2 =
    x ^ 2 - (2 * truncationMean ν B) * x + (truncationMean ν B) ^ 2 by intro x; ring]
  have hAdd := integral_add (hI₂.sub (hI.const_mul (2 * truncationMean ν B)))
    (integrable_const (truncationMean ν B ^ 2))
  simp only [Pi.sub_apply] at hAdd
  rw [hAdd, integral_sub hI₂ (hI.const_mul (2 * truncationMean ν B)), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change _ - (2 * truncationMean ν B) * truncationMean ν B + (truncationMean ν B) ^ 2 = _
  ring

theorem truncation_mean_square_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 1 ≤ B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    (truncationMean ν B) ^ 2 ≤ 4 * (∫ x : ℝ, |x| ^ p ∂ν) ^ 2 * B ^ (2 - p) := by
  have hMeanBound := truncation_mean_bound (zero_lt_one.trans_le hB) (by linarith : 1 ≤ p) hM hMean hMass
  have hSq := pow_le_pow_left₀ (abs_nonneg (truncationMean ν B)) hMeanBound 2
  rw [sq_abs, mul_pow] at hSq
  have hPow : (B ^ (1 - p)) ^ 2 ≤ B ^ (2 - p) := by
    rw [pow_two, ← Real.rpow_add (zero_lt_one.trans_le hB)]
    exact Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  calc
    _ ≤ (2 * (∫ x : ℝ, |x| ^ p ∂ν)) ^ 2 * (B ^ (1 - p)) ^ 2 := hSq
    _ ≤ (2 * (∫ x : ℝ, |x| ^ p ∂ν)) ^ 2 * B ^ (2 - p) := mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
    _ = _ := by ring

theorem truncation_variance_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 1 ≤ B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    |truncationVariance ν B - 1| ≤
      (4 * (∫ x : ℝ, |x| ^ p ∂ν) + 4 * (∫ x : ℝ, |x| ^ p ∂ν) ^ 2) * B ^ (2 - p) := by
  have hSecondBound := truncation_second_moment_bound hB hp hM hSecond hMass
  have hMeanBound := truncation_mean_square_bound hB hp hM hMean hMass
  rw [truncationVariance_eq_second_sub_mean_sq hp hM hMass]
  calc
    _ = |((∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) - 1) - truncationMean ν B ^ 2| := by congr 1; ring
    _ ≤ |(∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) - 1| + |truncationMean ν B ^ 2| := abs_sub _ _
    _ = |(∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) - 1| + truncationMean ν B ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg (truncationMean ν B))]
    _ ≤ _ := by linarith only [hSecondBound, hMeanBound]

theorem abs_sub_rpow_two_bound {p : ℝ} (hp : 0 ≤ p) (x y : ℝ) :
    |x - y| ^ p ≤ (2 : ℝ) ^ p * (|x| ^ p + |y| ^ p) := by
  rcases le_total |x| |y| with h | h
  · calc
      _ ≤ (2 * |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (by linarith [abs_sub x y]) hp
      _ = (2 : ℝ) ^ p * |y| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg y)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) p)) (by positivity)
  · calc
      _ ≤ (2 * |x|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (by linarith [abs_sub x y]) hp
      _ = (2 : ℝ) ^ p * |x| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg x)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg y) p)) (by positivity)

theorem conditional_raw_power_moment_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    (∫ x : ℝ, |x| ^ p ∂smallCoefficientLaw ν B) ≤ 2 * (∫ x : ℝ, |x| ^ p ∂ν) := by
  rw [smallCoefficientLaw_integral]
  exact mul_le_mul (truncation_inverse_mass_le_two hMass)
    (setIntegral_le_integral hM (ae_of_all _ (fun _ => by positivity)))
    (integral_nonneg (fun _ => by positivity)) (by norm_num)

theorem conditional_centered_power_moment_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 1 ≤ B) (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    Integrable (fun x : ℝ => |x - truncationMean ν B| ^ p) (smallCoefficientLaw ν B) ∧
      (∫ x : ℝ, |x - truncationMean ν B| ^ p ∂smallCoefficientLaw ν B) ≤
        (2 : ℝ) ^ p * (2 * (∫ x : ℝ, |x| ^ p ∂ν) + (2 * (∫ x : ℝ, |x| ^ p ∂ν)) ^ p) := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  let M := ∫ x : ℝ, |x| ^ p ∂ν
  have hMp : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hRawInt := smallCoefficientLaw_integrable (truncation_mass_ne_zero hMass) hM
  have hMajorantInt := (hRawInt.add (integrable_const (|truncationMean ν B| ^ p))).const_mul ((2 : ℝ) ^ p)
  have hInt : Integrable (fun x : ℝ => |x - truncationMean ν B| ^ p) (smallCoefficientLaw ν B) := by
    apply hMajorantInt.mono' (((measurable_id.sub_const _).abs.pow_const p).aestronglyMeasurable)
    exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact abs_sub_rpow_two_bound hp₀ x _)
  have hMeanBound : |truncationMean ν B| ≤ 2 * M := by
    have h := truncation_mean_bound (zero_lt_one.trans_le hB) hp hM hMean hMass
    exact h.trans (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith)))
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ x : ℝ, (2 : ℝ) ^ p * (|x| ^ p + |truncationMean ν B| ^ p) ∂smallCoefficientLaw ν B :=
      integral_mono hInt hMajorantInt (fun x => abs_sub_rpow_two_bound hp₀ x _)
    _ = (2 : ℝ) ^ p * ((∫ x : ℝ, |x| ^ p ∂smallCoefficientLaw ν B) + |truncationMean ν B| ^ p) := by
      rw [integral_const_mul, integral_add hRawInt (integrable_const _), integral_const]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (conditional_raw_power_moment_bound hM hMass)
      (Real.rpow_le_rpow (abs_nonneg _) hMeanBound hp₀)) (by positivity)

end KacFiniteMomentLimitSet
