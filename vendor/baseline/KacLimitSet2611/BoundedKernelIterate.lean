import Mathlib

/-! Actual recursively integrated kernel powers on a finite measure space.
Index n represents n+1 kernel factors; the diagonal integral is the closed chain. -/

open MeasureTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def kernelIterate (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => K x y
  | n+1, x, y => ∫ t, K x t * kernelIterate μ K n t y ∂μ

theorem kernelIterate_zero (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (x y : ℝ) :
    kernelIterate μ K 0 x y = K x y := rfl

theorem kernelIterate_succ (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    kernelIterate μ K (n+1) x y = ∫ t, K x t*kernelIterate μ K n t y ∂μ := rfl

theorem kernelIterate_abs_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ → ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y, |K x y| ≤ B)
    (n : ℕ) (x y : ℝ) : |kernelIterate μ K n x y| ≤ B*(B*μ.real univ)^n := by
  induction n generalizing x y with
  | zero => simpa only [kernelIterate_zero, pow_zero, mul_one] using hK x y
  | succ n ih =>
      rw [kernelIterate_succ]
      have hh := norm_integral_le_of_norm_le_const (μ := μ)
        (C := B*(B*(B*μ.real univ)^n)) (f := fun t => K x t*kernelIterate μ K n t y)
        (ae_of_all _ (fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hK x t) (ih t y) (abs_nonneg _) hB))
      rw [Real.norm_eq_abs] at hh
      convert hh using 1; ring

theorem continuous_kernelIterate (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ → ℝ → ℝ) (hK : Continuous (fun z : ℝ × ℝ => K z.1 z.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x y, |K x y| ≤ B) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => kernelIterate μ K n z.1 z.2) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
      apply continuous_of_dominated (bound := fun _ => B*(B*(B*μ.real univ)^n))
      · intro z
        exact ((hK.comp (continuous_const.prodMk continuous_id)).mul
          (ih.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      · intro z
        exact ae_of_all _ (fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb z.1 t) (kernelIterate_abs_le μ K B hB hb n t z.2)
            (abs_nonneg _) hB)
      · exact integrable_const _
      · exact ae_of_all _ (fun t =>
          (hK.comp (continuous_fst.prodMk continuous_const)).mul
            (ih.comp (continuous_const.prodMk continuous_snd)))

theorem integrable_kernelIterate_diagonal (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ → ℝ → ℝ) (hK : Continuous (fun z : ℝ × ℝ => K z.1 z.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x y, |K x y| ≤ B) (n : ℕ) :
    Integrable (fun x => kernelIterate μ K n x x) μ := by
  apply (integrable_const (B*(B*μ.real univ)^n)).mono'
    ((continuous_kernelIterate μ K hK B hB hb n).comp
      (continuous_id.prodMk continuous_id)).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    simpa only [Real.norm_eq_abs] using kernelIterate_abs_le μ K B hB hb n x x)

theorem tendsto_kernelIterate (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ N, Continuous (fun z : ℝ × ℝ => F N z.1 z.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ N x y, |F N x y| ≤ B)
    (ht : ∀ x y, Tendsto (fun N => F N x y) atTop (𝓝 (K x y)))
    (n : ℕ) (x y : ℝ) :
    Tendsto (fun N => kernelIterate μ (F N) n x y) atTop (𝓝 (kernelIterate μ K n x y)) := by
  induction n generalizing x y with
  | zero => exact ht x y
  | succ n ih =>
      apply tendsto_integral_of_dominated_convergence (fun _ => B*(B*(B*μ.real univ)^n))
      · intro N
        exact (((hF N).comp (continuous_const.prodMk continuous_id)).mul
          ((continuous_kernelIterate μ (F N) (hF N) B hB (hb N) n).comp
            (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      · exact integrable_const _
      · intro N
        exact ae_of_all _ (fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb N x t) (kernelIterate_abs_le μ (F N) B hB (hb N) n t y)
            (abs_nonneg _) hB)
      · exact ae_of_all _ (fun t => (ht x t).mul (ih t y))

theorem tendsto_integral_kernelIterate_diagonal (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ N, Continuous (fun z : ℝ × ℝ => F N z.1 z.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ N x y, |F N x y| ≤ B)
    (ht : ∀ x y, Tendsto (fun N => F N x y) atTop (𝓝 (K x y))) (n : ℕ) :
    Tendsto (fun N => ∫ x, kernelIterate μ (F N) n x x ∂μ) atTop
      (𝓝 (∫ x, kernelIterate μ K n x x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B*(B*μ.real univ)^n)
  · intro N
    exact (integrable_kernelIterate_diagonal μ (F N) (hF N) B hB (hb N) n).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs] using kernelIterate_abs_le μ (F N) B hB (hb N) n x x)
  · exact ae_of_all _ (fun x => tendsto_kernelIterate μ K F hF B hB hb ht n x x)

end KacLimitSet2611
