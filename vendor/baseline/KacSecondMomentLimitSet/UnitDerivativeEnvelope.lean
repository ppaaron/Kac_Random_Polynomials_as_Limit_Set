import KacSecondMomentLimitSet.UnitGaussianJetIntegrals
import KacLimitSet2611.GaussianUnitDerivativeTail

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611
open scoped ContDiff

namespace KacSecondMomentLimitSet

theorem abs_le_left_add_unit_derivative_integral {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hDeriv : Continuous (deriv f)) {a x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    |f x| ≤ |f a| + ∫ t, |deriv f (a + t)| ∂unitIntervalMeasure := by
  have hDisplacement := norm_sub_le_integral_of_norm_deriv_le_of_le hx.1
    hf.continuous.continuousOn hf.differentiableOn
    (ae_of_all _ (fun t _ => le_refl ‖deriv f t‖)) (hDeriv.norm.intervalIntegrable a x)
  have hMono := intervalIntegral.integral_mono_interval (μ := volume) (le_refl a) hx.1 hx.2
    (ae_of_all _ (fun _ => norm_nonneg _)) (hDeriv.norm.intervalIntegrable a (a + 1))
  have hTri : |f x| ≤ |f x - f a| + |f a| := by
    simpa only [sub_add_cancel] using abs_add_le (f x - f a) (f a)
  rw [unitInterval_integral_translate (fun t => |deriv f t|) a]
  simp only [Real.norm_eq_abs] at hDisplacement hMono
  linarith only [hTri, hDisplacement, hMono]

theorem gaussian_higher_jet_unit_variation (r : ℕ) (a : ℝ) (sample : ℕ → ℝ)
    {x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    |iteratedDeriv r (fun t => gaussianRegularProcess t sample) x| ≤
      |iteratedDeriv r (fun t => gaussianRegularProcess t sample) a| + gaussianUnitJetIntegral (r + 1) a sample := by
  have hDiff := (gaussianRegularProcess_contDiff_infty sample).differentiable_iteratedDeriv r
    (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top r))
  have hDeriv : Continuous (deriv (iteratedDeriv r (fun t => gaussianRegularProcess t sample))) := by
    rw [← iteratedDeriv_succ]
    exact continuous_gaussianRegularHigherJet (r + 1) sample
  have hh := abs_le_left_add_unit_derivative_integral hDiff hDeriv hx
  simpa only [← iteratedDeriv_succ, gaussianUnitJetIntegral] using hh

noncomputable def gaussianUnitDerivativeEnvelope (a : ℝ) (sample : ℕ → ℝ) : ℝ :=
  (|iteratedDeriv 1 (fun t => gaussianRegularProcess t sample) a| +
    |iteratedDeriv 2 (fun t => gaussianRegularProcess t sample) a| +
    gaussianUnitJetIntegral 2 a sample + gaussianUnitJetIntegral 3 a sample) / 4

theorem gaussianUnitDerivativeEnvelope_nonnegative (a : ℝ) (sample : ℕ → ℝ) :
    0 ≤ gaussianUnitDerivativeEnvelope a sample := by
  dsimp only [gaussianUnitDerivativeEnvelope]
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (gaussianUnitJetIntegral_nonnegative _ _ _)) (gaussianUnitJetIntegral_nonnegative _ _ _)) (by norm_num)

theorem measurable_gaussianUnitDerivativeEnvelope (a : ℝ) :
    Measurable (gaussianUnitDerivativeEnvelope a) :=
  ((((measurable_gaussianRegularHigherJet 1 a).abs.add (measurable_gaussianRegularHigherJet 2 a).abs).add
    (measurable_gaussianUnitJetIntegral 2 a)).add (measurable_gaussianUnitJetIntegral 3 a)).div_const 4

theorem gaussianUnitDerivativeEnvelope_bounds (a : ℝ) (sample : ℕ → ℝ)
    {x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    |deriv (fun t => gaussianRegularProcess t sample) x| ≤ 4 * gaussianUnitDerivativeEnvelope a sample ∧
      |deriv (deriv (fun t => gaussianRegularProcess t sample)) x| ≤ 4 * gaussianUnitDerivativeEnvelope a sample := by
  have h1 := gaussian_higher_jet_unit_variation 1 a sample hx
  have h2 := gaussian_higher_jet_unit_variation 2 a sample hx
  have hInt2 := gaussianUnitJetIntegral_nonnegative 2 a sample
  have hInt3 := gaussianUnitJetIntegral_nonnegative 3 a sample
  have hAbs1 := abs_nonneg (iteratedDeriv 1 (fun t => gaussianRegularProcess t sample) a)
  have hAbs2 := abs_nonneg (iteratedDeriv 2 (fun t => gaussianRegularProcess t sample) a)
  dsimp only [gaussianUnitDerivativeEnvelope]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h1 h2 hAbs1 hAbs2 ⊢
  constructor <;> linarith only [h1, h2, hInt2, hInt3, hAbs1, hAbs2]

theorem gaussianUnitDerivativeBad_subset_envelope (a M : ℝ) :
    gaussianUnitDerivativeBad a M ⊆ {sample | M / 4 ≤ gaussianUnitDerivativeEnvelope a sample} := by
  rintro sample ⟨x, hx, hBad⟩
  have hh := gaussianUnitDerivativeEnvelope_bounds a sample hx
  change M / 4 ≤ gaussianUnitDerivativeEnvelope a sample
  rcases hBad with h | h <;> linarith only [h, hh.1, hh.2]

end KacSecondMomentLimitSet
