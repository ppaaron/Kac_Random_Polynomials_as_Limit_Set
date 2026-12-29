import KacLimitSet2611.WienerHopfDensity
import KacLimitSet2611.SechQuadratic

/-! Exact positivity and Schur contraction of the Wiener--Hopf quadratic form.
The final inequality applies to every L2 function on the actual finite interval. -/

open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whBilinear (μ : Measure ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, whDensity (z.1-z.2)*(f z.1*g z.2) ∂μ.prod μ

noncomputable def whWindowMeasure (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)

theorem whWindowMeasure_finite (L : ℝ) : IsFiniteMeasure (whWindowMeasure L) := by
  apply isFiniteMeasure_restrict.mpr
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem integrable_whPair {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z : ℝ × ℝ => whDensity (z.1-z.2)*(f z.1*g z.2)) (μ.prod μ) := by
  have hi := (integrable_sech_pair hf hg).const_mul (1/Real.pi)
  simpa only [whDensity, mul_assoc] using hi

theorem whBilinear_nonneg {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) : 0 ≤ whBilinear μ f f := by
  unfold whBilinear whDensity
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  exact mul_nonneg (by positivity) (integral_sech_quadratic_nonneg hf)

theorem whBilinear_symm (μ : Measure ℝ) [SFinite μ] (f g : ℝ → ℝ) :
    whBilinear μ f g = whBilinear μ g f := by
  unfold whBilinear
  rw [← integral_prod_swap]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change whDensity (z.2-z.1)*(f z.2*g z.1) = whDensity (z.1-z.2)*(g z.1*f z.2)
  rw [whDensity_sub_comm z.2 z.1]
  ring

theorem whBilinear_add_left {μ : Measure ℝ} {f g h : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    whBilinear μ (f+g) h = whBilinear μ f h + whBilinear μ g h := by
  unfold whBilinear
  simp only [Pi.add_apply, add_mul, mul_add]
  exact integral_add (integrable_whPair hf hh) (integrable_whPair hg hh)

theorem whBilinear_smul_left (μ : Measure ℝ) (f g : ℝ → ℝ) (c : ℝ) :
    whBilinear μ (c • f) g = c * whBilinear μ f g := by
  unfold whBilinear
  simp only [Pi.smul_apply, smul_eq_mul]
  have he : (fun z : ℝ × ℝ => whDensity (z.1-z.2)*(c*f z.1*g z.2)) =
    fun z => c*(whDensity (z.1-z.2)*(f z.1*g z.2)) := by funext z; ring
  rw [he, integral_const_mul]

theorem whBilinear_add_right {μ : Measure ℝ} [SFinite μ] {f g h : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    whBilinear μ f (g+h) = whBilinear μ f g + whBilinear μ f h := by
  rw [whBilinear_symm μ f, whBilinear_add_left hg hh hf,
    whBilinear_symm μ g, whBilinear_symm μ h]

theorem whBilinear_smul_right (μ : Measure ℝ) [SFinite μ] (f g : ℝ → ℝ) (c : ℝ) :
    whBilinear μ f (c • g) = c * whBilinear μ f g := by
  rw [whBilinear_symm μ f, whBilinear_smul_left, whBilinear_symm μ g]

/-- A weighted squared term is at most the ordinary L2 energy when rows have mass <=1. -/
theorem integral_wh_left_sq_le {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hrow : ∀ x, (∫ y, whDensity (x-y) ∂μ) ≤ 1) :
    (∫ z : ℝ × ℝ, whDensity (z.1-z.2)*f z.1^2 ∂μ.prod μ) ≤ ∫ x, f x^2 ∂μ := by
  have hi : Integrable (fun z : ℝ × ℝ => whDensity (z.1-z.2)*f z.1^2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_whPair hf.integrable_sq (integrable_const (1:ℝ))
  rw [integral_prod _ hi]
  apply integral_mono_ae hi.integral_prod_left hf.integrable_sq
  apply ae_of_all
  intro x
  change (∫ y, whDensity (x-y)*f x^2 ∂μ) ≤ f x^2
  rw [integral_mul_const]
  exact mul_le_of_le_one_left (sq_nonneg _) (hrow x)

theorem whBilinear_le_sq {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hrow : ∀ x, (∫ y, whDensity (x-y) ∂μ) ≤ 1) :
    whBilinear μ f f ≤ ∫ x, f x^2 ∂μ := by
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hl : Integrable (fun z : ℝ × ℝ => whDensity (z.1-z.2)*f z.1^2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_whPair hf.integrable_sq (integrable_const (1:ℝ))
  have hr : Integrable (fun z : ℝ × ℝ => whDensity (z.1-z.2)*f z.2^2) (μ.prod μ) := by
    simpa only [one_mul] using integrable_whPair (integrable_const (1:ℝ)) hf.integrable_sq
  have hsame : (∫ z : ℝ × ℝ, whDensity (z.1-z.2)*f z.2^2 ∂μ.prod μ) =
      ∫ z : ℝ × ℝ, whDensity (z.1-z.2)*f z.1^2 ∂μ.prod μ := by
    rw [← integral_prod_swap]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      change whDensity (z.2-z.1)*f z.1^2 = whDensity (z.1-z.2)*f z.1^2
      rw [whDensity_sub_comm z.2 z.1])
  have hb := integral_mono ((integrable_whPair hfi hfi).const_mul 2) (hl.add hr)
    (fun z => by
      dsimp only [Pi.add_apply]
      have hm := mul_nonneg (whDensity_pos (z.1-z.2)).le (sq_nonneg (f z.1-f z.2))
      nlinarith)
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul, integral_add hl hr, hsame] at hb
  have hh := integral_wh_left_sq_le hf hrow
  change whBilinear μ f f ≤ ∫ x, f x^2 ∂μ
  dsimp only [whBilinear] at *
  linarith

/-- The genuine interval kernel has the full positive-contraction quadratic inequality. -/
theorem whWindow_quadratic_bounds (L : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (whWindowMeasure L)) :
    0 ≤ whBilinear (whWindowMeasure L) f f ∧
      whBilinear (whWindowMeasure L) f f ≤ ∫ x, f x^2 ∂whWindowMeasure L := by
  letI := whWindowMeasure_finite L
  exact ⟨whBilinear_nonneg (hf.integrable (by norm_num)),
    whBilinear_le_sq hf (fun x => whDensity_row_mass_le_one x (Icc 0 L))⟩

end KacLimitSet2611
