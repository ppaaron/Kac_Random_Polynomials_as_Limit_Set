import KacLimitSet2611.WienerHopfL2

/-! Identification of the bounded L2 operator with its genuine integral formula.
The equality is almost everywhere, as required for L2 equivalence classes. -/

open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whKernelApply (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, whDensity (x-y)*f y ∂μ

theorem integrable_whKernelSection {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (x : ℝ) :
    Integrable (fun y => whDensity (x-y)*f y) μ := by
  apply hf.bdd_mul (c := 1/Real.pi)
  · exact (continuous_whDensity.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (whDensity_pos _)]
      exact whDensity_le _)

theorem whKernelApply_norm_bound {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (x : ℝ) :
    ‖whKernelApply μ f x‖ ≤ (1/Real.pi)*(∫ y, ‖f y‖ ∂μ) := by
  unfold whKernelApply
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul (1/Real.pi))
  exact ae_of_all _ (fun y => by
    rw [norm_mul, Real.norm_eq_abs (whDensity _), abs_of_pos (whDensity_pos _)]
    exact mul_le_mul_of_nonneg_right (whDensity_le _) (norm_nonneg _))

theorem memLp_whKernelApply {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) : MemLp (whKernelApply μ f) 2 μ := by
  have hi := (integrable_whPair (integrable_const (1:ℝ)) hf).integral_prod_left
  simp only [one_mul] at hi
  apply MemLp.of_bound hi.aestronglyMeasurable ((1/Real.pi)*(∫ y, ‖f y‖ ∂μ))
  exact ae_of_all _ (whKernelApply_norm_bound hf)

theorem integral_whKernelApply_mul {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, whKernelApply μ f x * g x ∂μ) = whBilinear μ f g := by
  rw [whBilinear_symm μ f g]
  unfold whBilinear
  rw [integral_prod _ (integrable_whPair hg hf)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫ y, whDensity (x-y)*f y ∂μ)*g x =
    ∫ y, whDensity (x-y)*(g x*f y) ∂μ
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by ring)

noncomputable def whIntegralL2 (L : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    Lp ℝ 2 (whWindowMeasure L) := by
  letI := whWindowMeasure_finite L
  exact (memLp_whKernelApply ((Lp.memLp f).integrable (by norm_num))).toLp
    (whKernelApply (whWindowMeasure L) f)

theorem whIntegralL2_ae (L : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    whIntegralL2 L f =ᵐ[whWindowMeasure L] whKernelApply (whWindowMeasure L) f := by
  letI := whWindowMeasure_finite L
  exact MemLp.coeFn_toLp _

theorem whIntegralL2_inner (L : ℝ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    inner ℝ (whIntegralL2 L f) g = whBilinear (whWindowMeasure L) f g := by
  letI := whWindowMeasure_finite L
  rw [L2.inner_def]
  calc
    (∫ x, inner ℝ (whIntegralL2 L f x) (g x) ∂whWindowMeasure L) =
        ∫ x, whKernelApply (whWindowMeasure L) f x * g x ∂whWindowMeasure L := by
      apply integral_congr_ae
      filter_upwards [whIntegralL2_ae L f] with x hx
      rw [hx]
      exact RCLike.inner_apply' _ _
    _ = _ := integral_whKernelApply_mul ((Lp.memLp f).integrable (by norm_num))
      ((Lp.memLp g).integrable (by norm_num))

theorem whOperator_eq_integralL2 (L : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    whOperator L f = whIntegralL2 L f := by
  apply ext_inner_right ℝ
  intro g
  rw [whOperator_inner, whIntegralL2_inner]

/-- The positive contraction is the actual truncated convolution operator. -/
theorem whOperator_ae_integral (L : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    ∀ᵐ x ∂whWindowMeasure L, whOperator L f x =
      ∫ y in Icc 0 L, whDensity (x-y)*f y := by
  rw [whOperator_eq_integralL2]
  exact whIntegralL2_ae L f

end KacLimitSet2611
