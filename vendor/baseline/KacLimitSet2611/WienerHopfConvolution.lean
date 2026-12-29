import KacLimitSet2611.WienerHopfFourierConvention

/-! Actual convolution powers of the spatial probability density.
Index n denotes n+1 kernel factors, so no Dirac distribution is represented by a function. -/

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution FourierTransform

namespace KacLimitSet2611

noncomputable def whConvolutionDensity : ℕ → ℝ → ℝ
  | 0 => whDensity
  | n+1 => whDensity ⋆[ContinuousLinearMap.mul ℝ ℝ] whConvolutionDensity n

theorem whConvolutionDensity_zero : whConvolutionDensity 0 = whDensity := rfl

theorem whConvolutionDensity_succ (n : ℕ) (x : ℝ) :
    whConvolutionDensity (n+1) x = ∫ t : ℝ, whDensity t * whConvolutionDensity n (x-t) := rfl

theorem integrable_whConvolutionDensity (n : ℕ) : Integrable (whConvolutionDensity n) := by
  induction n with
  | zero => exact integrable_whDensity
  | succ n ih => exact integrable_whDensity.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) ih

theorem whConvolutionDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ whConvolutionDensity n x := by
  induction n generalizing x with
  | zero => exact (whDensity_pos x).le
  | succ n ih =>
      rw [whConvolutionDensity_succ]
      exact integral_nonneg (fun t => mul_nonneg (whDensity_pos t).le (ih (x-t)))

theorem whDensity_norm_bddAbove : BddAbove (range fun x : ℝ => ‖whDensity x‖) := by
  refine ⟨1/Real.pi, ?_⟩
  rintro y ⟨x, rfl⟩
  simpa only [Real.norm_eq_abs, abs_of_pos (whDensity_pos x)] using whDensity_le x

theorem continuous_whConvolutionDensity (n : ℕ) : Continuous (whConvolutionDensity n) := by
  cases n with
  | zero => exact continuous_whDensity
  | succ n =>
      exact whDensity_norm_bddAbove.continuous_convolution_left_of_integrable
        (ContinuousLinearMap.mul ℝ ℝ) continuous_whDensity (integrable_whConvolutionDensity n)

theorem integral_whConvolutionDensity (n : ℕ) : (∫ x : ℝ, whConvolutionDensity n x) = 1 := by
  induction n with
  | zero => exact integral_whDensity
  | succ n ih =>
      rw [whConvolutionDensity, integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
        integrable_whDensity (integrable_whConvolutionDensity n), integral_whDensity, ih]
      simp

theorem whConvolutionDensity_le (n : ℕ) (x : ℝ) : whConvolutionDensity n x ≤ 1/Real.pi := by
  cases n with
  | zero => exact whDensity_le x
  | succ n =>
      rw [whConvolutionDensity_succ]
      have hi := ((integrable_whConvolutionDensity n).comp_sub_left x).const_mul (1/Real.pi)
      have hh := integral_mono_of_nonneg
        (f := fun t : ℝ => whDensity t*whConvolutionDensity n (x-t))
        (g := fun t : ℝ => (1/Real.pi)*whConvolutionDensity n (x-t))
        (ae_of_all _ (fun t => mul_nonneg (whDensity_pos t).le (whConvolutionDensity_nonneg n (x-t)))) hi
        (ae_of_all _ (fun t => mul_le_mul_of_nonneg_right (whDensity_le t) (whConvolutionDensity_nonneg n (x-t))))
      simpa only [integral_const_mul, integral_sub_left_eq_self, integral_whConvolutionDensity, mul_one] using hh

theorem whConvolutionDensity_complex_succ (n : ℕ) :
    (fun x : ℝ => (whConvolutionDensity (n+1) x : ℂ)) =
      (fun x : ℝ => (whDensity x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ => (whConvolutionDensity n x : ℂ)) := by
  funext x
  simp only [whConvolutionDensity_succ, convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => Complex.ofReal_mul _ _)

theorem fourier_whConvolutionDensity (n : ℕ) (t : ℝ) :
    𝓕 (fun x : ℝ => (whConvolutionDensity n x : ℂ)) t =
      (kacSpectralWeight (2*Real.pi*t) : ℂ)^(n+1) := by
  induction n with
  | zero => simpa only [whConvolutionDensity, Nat.zero_add, pow_one] using fourier_whDensity t
  | succ n ih =>
      rw [whConvolutionDensity_complex_succ]
      erw [Real.fourier_mul_convolution_eq integrable_whDensity.ofReal
          (integrable_whConvolutionDensity n).ofReal
          (Complex.continuous_ofReal.comp continuous_whDensity)
          (Complex.continuous_ofReal.comp (continuous_whConvolutionDensity n))]
      erw [fourier_whDensity, ih, pow_succ]
      ring

end KacLimitSet2611
