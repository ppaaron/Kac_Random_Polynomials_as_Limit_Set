import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KacFiniteMomentLimitSet

theorem real_gaussian_absolute_exponential {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) :
    Integrable (fun sample => Real.exp |X sample|) μ ∧
      (∫ sample, Real.exp |X sample| ∂μ) ≤ 2 * Real.exp ((v : ℝ) / 2) := by
  have hInt (t : ℝ) : Integrable (fun sample => Real.exp (t * X sample)) μ := by
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal hX.map_eq]
    exact Real.exp_pos _
  have hValue (t : ℝ) : (∫ sample, Real.exp (t * X sample) ∂μ) = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    change mgf X μ t = _
    rw [mgf_gaussianReal hX.map_eq, zero_mul, zero_add]
  have hPoint (sample : Ω) : Real.exp |X sample| ≤
      Real.exp (1 * X sample) + Real.exp ((-1) * X sample) := by
    simp only [one_mul, neg_one_mul]
    rcases le_total 0 (X sample) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hAbs : Integrable (fun sample => Real.exp |X sample|) μ := by
    apply ((hInt 1).add (hInt (-1))).mono' hX.aemeasurable.abs.exp.aestronglyMeasurable
    exact ae_of_all _ (fun sample => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hPoint sample)
  refine ⟨hAbs, ?_⟩
  have h := integral_mono hAbs ((hInt 1).add (hInt (-1))) hPoint
  simp only [Pi.add_apply] at h
  rw [integral_add (hInt 1) (hInt (-1)), hValue 1, hValue (-1)] at h
  norm_num only [one_pow, neg_one_sq, mul_one] at h
  linarith only [h]

theorem real_gaussian_absolute_power_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (n : ℕ) :
    Integrable (fun sample => |X sample| ^ n) μ ∧
      (∫ sample, |X sample| ^ n ∂μ) ≤ 2 * (n.factorial : ℝ) * Real.exp ((v : ℝ) / 2) := by
  obtain ⟨hInt, hBound⟩ := real_gaussian_absolute_exponential hX
  have hPoint (sample : Ω) : |X sample| ^ n ≤ (n.factorial : ℝ) * Real.exp |X sample| := by
    have h := Real.pow_div_factorial_le_exp |X sample| (abs_nonneg _) n
    have hFact : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hMul := (div_le_iff₀ hFact).mp h
    simpa only [mul_comm] using hMul
  have hPower : Integrable (fun sample => |X sample| ^ n) μ := by
    apply (hInt.const_mul (n.factorial : ℝ)).mono' (hX.aemeasurable.abs.pow_const n).aestronglyMeasurable
    exact ae_of_all _ (fun sample => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) n)]
      exact hPoint sample)
  refine ⟨hPower, ?_⟩
  have h := integral_mono hPower (hInt.const_mul (n.factorial : ℝ)) hPoint
  rw [integral_const_mul] at h
  have hScale := mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg n.factorial)
  nlinarith only [h, hScale]

theorem centered_real_gaussian_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : HasGaussianLaw X μ) (hMean : (∫ sample, X sample ∂μ) = 0) :
    HasLaw X (gaussianReal 0 (Real.toNNReal (variance X μ))) μ := by
  refine ⟨hX.aemeasurable, ?_⟩
  have h := hX.isGaussian_map.eq_gaussianReal (μ.map X)
  rw [integral_map hX.aemeasurable aestronglyMeasurable_id,
    variance_map aemeasurable_id hX.aemeasurable] at h
  simpa only [id_eq, Function.id_comp, hMean] using h

theorem centered_real_gaussian_absolute_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {V : ℝ}
    (hX : HasGaussianLaw X μ) (hMean : (∫ sample, X sample ∂μ) = 0)
    (hVar : variance X μ ≤ V) (n : ℕ) :
    Integrable (fun sample => |X sample| ^ n) μ ∧
      (∫ sample, |X sample| ^ n ∂μ) ≤ 2 * (n.factorial : ℝ) * Real.exp (V / 2) := by
  obtain ⟨hInt, hBound⟩ := real_gaussian_absolute_power_moment (centered_real_gaussian_hasLaw hX hMean) n
  rw [Real.coe_toNNReal _ (variance_nonneg X μ)] at hBound
  refine ⟨hInt, hBound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hVar])) (by positivity)

end KacFiniteMomentLimitSet
