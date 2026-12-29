import KacLimitSet2611.SechFeature

/-! Positivity of the actual infinite-dimensional sech kernel quadratic form.
The test function is any integrable real function, not just a finite vector.
All limit exchanges use the uniform section bound and dominated convergence. -/

open MeasureTheory Filter Finset
open scoped Topology

namespace KacLimitSet2611

theorem integrable_sechFeature_mul {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (n : ℕ) : Integrable (fun x => sechFeature n x * f x) μ :=
  hf.bdd_mul (continuous_sechFeature n).aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using abs_sechFeature_le_one n x))

theorem continuous_sechSection_pair (N : ℕ) :
    Continuous (fun z : ℝ × ℝ => sechSection N z.1 z.2) := by
  unfold sechSection
  exact continuous_finset_sum _ (fun n _ =>
    ((continuous_sechFeature n).comp continuous_fst).mul
      ((continuous_sechFeature n).comp continuous_snd))

theorem integrable_sechSection_pair {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (N : ℕ) :
    Integrable (fun z : ℝ × ℝ => sechSection N z.1 z.2 * (f z.1*g z.2)) (μ.prod μ) :=
  (hf.mul_prod hg).bdd_mul (continuous_sechSection_pair N).aestronglyMeasurable
    (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using sechSection_abs_le_one N z.1 z.2))

theorem integrable_sech_pair {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z : ℝ × ℝ => (Real.cosh (z.1-z.2))⁻¹ * (f z.1*g z.2)) (μ.prod μ) := by
  apply (hf.mul_prod hg).bdd_mul (c := 1)
    ((Real.continuous_cosh.comp (continuous_fst.sub continuous_snd)).inv₀
      (fun z => (Real.cosh_pos _).ne')).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh _))

theorem integral_sechSection_eq_sum_sq {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (N : ℕ) :
    (∫ z : ℝ × ℝ, sechSection N z.1 z.2*(f z.1*f z.2) ∂μ.prod μ) =
      ∑ n ∈ range N, (∫ x, sechFeature n x*f x ∂μ)^2 := by
  have he : (fun z : ℝ × ℝ => sechSection N z.1 z.2*(f z.1*f z.2)) =
      fun z => ∑ n ∈ range N, (sechFeature n z.1*f z.1)*(sechFeature n z.2*f z.2) := by
    funext z
    simp only [sechSection, sum_mul]
    apply sum_congr rfl
    intro n _
    ring
  rw [he, integral_finset_sum]
  · apply sum_congr rfl
    intro n _
    simpa only [pow_two] using integral_prod_mul (μ := μ) (ν := μ)
      (fun x => sechFeature n x*f x) (fun x => sechFeature n x*f x)
  · intro n _
    exact (integrable_sechFeature_mul hf n).mul_prod (integrable_sechFeature_mul hf n)

theorem tendsto_integral_sechSection {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Tendsto (fun N => ∫ z : ℝ × ℝ, sechSection N z.1 z.2*(f z.1*g z.2) ∂μ.prod μ)
      atTop (𝓝 (∫ z : ℝ × ℝ, (Real.cosh (z.1-z.2))⁻¹*(f z.1*g z.2) ∂μ.prod μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z : ℝ × ℝ => |f z.1| * |g z.2|)
  · intro N
    exact (integrable_sechSection_pair hf hg N).aestronglyMeasurable
  · exact hf.abs.mul_prod hg.abs
  · intro N
    apply ae_of_all
    intro z
    have hh := mul_le_mul_of_nonneg_right (sechSection_abs_le_one N z.1 z.2)
      (abs_nonneg (f z.1*g z.2))
    simpa only [Real.norm_eq_abs, abs_mul, one_mul] using hh
  · exact ae_of_all _ (fun z => (tendsto_sechSection z.1 z.2).mul_const _)

theorem integral_sech_quadratic_nonneg {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) :
    0 ≤ ∫ z : ℝ × ℝ, (Real.cosh (z.1-z.2))⁻¹*(f z.1*f z.2) ∂μ.prod μ := by
  apply ge_of_tendsto (tendsto_integral_sechSection hf hf)
  apply Eventually.of_forall
  intro N
  rw [integral_sechSection_eq_sum_sq hf]
  exact sum_nonneg (fun n _ => sq_nonneg _)

end KacLimitSet2611
