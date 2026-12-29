import KacLimitSet2611.WienerHopfKernelPowers
import KacLimitSet2611.WienerHopfConvolution

/-! General interval kernel powers are dominated by the actual whole-line
convolution density, uniformly in both interval endpoints. -/

open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whIntervalKernel (a b : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  kernelIterate (volume.restrict (Icc a b)) (fun u v => whDensity (u-v)) n x y

theorem whIntervalMeasure_finite (a b : ℝ) : IsFiniteMeasure (volume.restrict (Icc a b)) := by
  apply isFiniteMeasure_restrict.mpr
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem whIntervalKernel_zero (a b x y : ℝ) :
    whIntervalKernel a b 0 x y = whDensity (x-y) := rfl

theorem whIntervalKernel_succ (a b : ℝ) (n : ℕ) (x y : ℝ) :
    whIntervalKernel a b (n+1) x y =
      ∫ t in Icc a b, whDensity (x-t)*whIntervalKernel a b n t y := rfl

theorem whPowerKernel_eq_interval (L : ℝ) (n : ℕ) (x y : ℝ) :
    whPowerKernel L n x y = whIntervalKernel 0 L n x y := rfl

theorem continuous_whIntervalKernel (a b : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => whIntervalKernel a b n z.1 z.2) := by
  letI := whIntervalMeasure_finite a b
  apply continuous_kernelIterate _ _
    (continuous_whDensity.comp (continuous_fst.sub continuous_snd)) (1/Real.pi) (by positivity)
  intro x y
  rw [abs_of_pos (whDensity_pos _)]
  exact whDensity_le _

theorem whIntervalKernel_nonneg (a b : ℝ) (n : ℕ) (x y : ℝ) :
    0 ≤ whIntervalKernel a b n x y := by
  induction n generalizing x y with
  | zero => exact (whDensity_pos _).le
  | succ n ih =>
      exact integral_nonneg (fun t => mul_nonneg (whDensity_pos _).le (ih t y))

theorem integrable_whConvolutionStep (n : ℕ) (x y : ℝ) :
    Integrable (fun t : ℝ => whDensity (x-t)*whConvolutionDensity n (t-y)) := by
  apply ((integrable_whDensity.comp_sub_left x).mul_const (1/Real.pi)).mono'
    (((continuous_whDensity.comp (continuous_const.sub continuous_id)).mul
      ((continuous_whConvolutionDensity n).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
  exact ae_of_all _ (fun t => by
    change ‖whDensity (x-t)*whConvolutionDensity n (t-y)‖ ≤ whDensity (x-t)*(1/Real.pi)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (whDensity_pos _).le
      (whConvolutionDensity_nonneg n _))]
    exact mul_le_mul_of_nonneg_left (whConvolutionDensity_le n _) (whDensity_pos _).le)

theorem whConvolutionDensity_succ_shifted (n : ℕ) (x y : ℝ) :
    (∫ t : ℝ, whDensity (x-t)*whConvolutionDensity n (t-y)) =
      whConvolutionDensity (n+1) (x-y) := by
  have he : (fun t : ℝ => whDensity (x-t)*whConvolutionDensity n (t-y)) =
      fun t => whDensity (x-t)*whConvolutionDensity n ((x-y)-(x-t)) := by
    funext t
    congr 2
    ring
  rw [he]
  exact (integral_sub_left_eq_self
    (fun s : ℝ => whDensity s*whConvolutionDensity n ((x-y)-s)) volume x).trans
      (whConvolutionDensity_succ n (x-y)).symm

theorem whIntervalKernel_le_convolution (a b : ℝ) (n : ℕ) (x y : ℝ) :
    whIntervalKernel a b n x y ≤ whConvolutionDensity n (x-y) := by
  induction n generalizing x y with
  | zero => exact le_rfl
  | succ n ih =>
      rw [whIntervalKernel_succ]
      calc
        _ ≤ ∫ t in Icc a b, whDensity (x-t)*whConvolutionDensity n (t-y) := by
          apply integral_mono_of_nonneg
            (ae_of_all _ (fun t => mul_nonneg (whDensity_pos _).le (whIntervalKernel_nonneg a b n t y)))
            (integrable_whConvolutionStep n x y).integrableOn
          exact ae_of_all _ (fun t => mul_le_mul_of_nonneg_left (ih t y) (whDensity_pos _).le)
        _ ≤ ∫ t : ℝ, whDensity (x-t)*whConvolutionDensity n (t-y) :=
          setIntegral_le_integral (integrable_whConvolutionStep n x y)
            (ae_of_all _ (fun t => mul_nonneg (whDensity_pos _).le (whConvolutionDensity_nonneg n _)))
        _ = _ := whConvolutionDensity_succ_shifted n x y

theorem whIntervalKernel_le (a b : ℝ) (n : ℕ) (x y : ℝ) :
    whIntervalKernel a b n x y ≤ 1/Real.pi :=
  (whIntervalKernel_le_convolution a b n x y).trans (whConvolutionDensity_le n _)

theorem whIntervalKernel_abs_le (a b : ℝ) (n : ℕ) (x y : ℝ) :
    |whIntervalKernel a b n x y| ≤ 1/Real.pi := by
  rw [abs_of_nonneg (whIntervalKernel_nonneg a b n x y)]
  exact whIntervalKernel_le a b n x y

theorem integrable_whIntervalKernel_step (a b : ℝ) (n : ℕ) (x y : ℝ) :
    Integrable (fun t : ℝ => whDensity (x-t)*whIntervalKernel a b n t y) := by
  apply ((integrable_whDensity.comp_sub_left x).mul_const (1/Real.pi)).mono'
    (((continuous_whDensity.comp (continuous_const.sub continuous_id)).mul
      ((continuous_whIntervalKernel a b n).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
  exact ae_of_all _ (fun t => by
    change ‖whDensity (x-t)*whIntervalKernel a b n t y‖ ≤ whDensity (x-t)*(1/Real.pi)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (whDensity_pos _).le
      (whIntervalKernel_nonneg a b n _ _))]
    exact mul_le_mul_of_nonneg_left (whIntervalKernel_le a b n _ _) (whDensity_pos _).le)

end KacLimitSet2611
