import KacLimitSet2611.WienerHopfKernelMinor

/-! Actual integrated Fredholm coefficients and coefficientwise finite-section convergence. -/

open Matrix MeasureTheory Filter Finset Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def whCubeMeasure (L : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => whWindowMeasure L)

theorem whCubeMeasure_finite (L : ℝ) (k : ℕ) : IsFiniteMeasure (whCubeMeasure L k) := by
  letI := whWindowMeasure_finite L
  exact inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin k => whWindowMeasure L)))

theorem whCubeMeasure_real_univ (L : ℝ) (hL : 0 ≤ L) (k : ℕ) :
    (whCubeMeasure L k).real univ = L^k := by
  letI := whWindowMeasure_finite L
  simp only [Measure.real, whCubeMeasure, Measure.pi_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  change ((whWindowMeasure L).real univ)^k = L^k
  rw [whWindowMeasure_real_univ L hL]

theorem integrable_whKernelMinor (L : ℝ) (k : ℕ) :
    Integrable (whKernelMinor k) (whCubeMeasure L k) := by
  letI := whCubeMeasure_finite L k
  apply (integrable_const ((1/Real.pi)^k)).mono' (continuous_whKernelMinor k).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg ((whKernelMinor_bounds k x).1)]
    exact (whKernelMinor_bounds k x).2)

theorem integrable_whSectionKernelMinor (L : ℝ) (N k : ℕ) :
    Integrable (whSectionKernelMinor N k) (whCubeMeasure L k) := by
  letI := whCubeMeasure_finite L k
  apply (integrable_const ((1/Real.pi)^k)).mono' (continuous_whSectionKernelMinor N k).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg ((whSectionKernelMinor_bounds N k x).1)]
    exact (whSectionKernelMinor_bounds N k x).2)

noncomputable def whFredholmCoeff (L : ℝ) (k : ℕ) : ℝ :=
  (∫ x, whKernelMinor k x ∂whCubeMeasure L k)/(k.factorial : ℝ)

noncomputable def whSectionFredholmCoeff (L : ℝ) (N k : ℕ) : ℝ :=
  (∫ x, whSectionKernelMinor N k x ∂whCubeMeasure L k)/(k.factorial : ℝ)

theorem whFredholmCoeff_bounds (L : ℝ) (hL : 0 ≤ L) (k : ℕ) :
    0 ≤ whFredholmCoeff L k ∧ whFredholmCoeff L k ≤ (L/Real.pi)^k/(k.factorial : ℝ) := by
  letI := whCubeMeasure_finite L k
  have h0 := integral_nonneg (μ := whCubeMeasure L k) (f := whKernelMinor k)
    (fun x => (whKernelMinor_bounds k x).1)
  have h1 := integral_mono_of_nonneg (μ := whCubeMeasure L k)
    (f := whKernelMinor k) (g := fun _ => (1/Real.pi)^k)
    (ae_of_all _ (fun x => (whKernelMinor_bounds k x).1)) (integrable_const ((1/Real.pi)^k))
    (ae_of_all _ (fun x => (whKernelMinor_bounds k x).2))
  rw [integral_const, smul_eq_mul, whCubeMeasure_real_univ L hL] at h1
  have he : L^k*(1/Real.pi)^k = (L/Real.pi)^k := by rw [← mul_pow]; congr 1; ring
  rw [he] at h1
  exact ⟨div_nonneg h0 (by positivity), div_le_div_of_nonneg_right h1 (by positivity)⟩

theorem whSectionFredholmCoeff_bounds (L : ℝ) (hL : 0 ≤ L) (N k : ℕ) :
    0 ≤ whSectionFredholmCoeff L N k ∧
      whSectionFredholmCoeff L N k ≤ (L/Real.pi)^k/(k.factorial : ℝ) := by
  letI := whCubeMeasure_finite L k
  have h0 := integral_nonneg (μ := whCubeMeasure L k) (f := whSectionKernelMinor N k)
    (fun x => (whSectionKernelMinor_bounds N k x).1)
  have h1 := integral_mono_of_nonneg (μ := whCubeMeasure L k)
    (f := whSectionKernelMinor N k) (g := fun _ => (1/Real.pi)^k)
    (ae_of_all _ (fun x => (whSectionKernelMinor_bounds N k x).1)) (integrable_const ((1/Real.pi)^k))
    (ae_of_all _ (fun x => (whSectionKernelMinor_bounds N k x).2))
  rw [integral_const, smul_eq_mul, whCubeMeasure_real_univ L hL] at h1
  have he : L^k*(1/Real.pi)^k = (L/Real.pi)^k := by rw [← mul_pow]; congr 1; ring
  rw [he] at h1
  exact ⟨div_nonneg h0 (by positivity), div_le_div_of_nonneg_right h1 (by positivity)⟩

theorem tendsto_whSectionFredholmCoeff (L : ℝ) (k : ℕ) :
    Tendsto (fun N => whSectionFredholmCoeff L N k) atTop (𝓝 (whFredholmCoeff L k)) := by
  letI := whCubeMeasure_finite L k
  have ht : Tendsto (fun N => ∫ x, whSectionKernelMinor N k x ∂whCubeMeasure L k)
      atTop (𝓝 (∫ x, whKernelMinor k x ∂whCubeMeasure L k)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1/Real.pi)^k)
    · intro N
      exact (continuous_whSectionKernelMinor N k).aestronglyMeasurable
    · exact integrable_const _
    · intro N
      exact ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((whSectionKernelMinor_bounds N k x).1)]
        exact (whSectionKernelMinor_bounds N k x).2)
    · exact ae_of_all _ (tendsto_whSectionKernelMinor k)
  exact ht.div_const _

theorem whFredholmCoeff_zero (L : ℝ) : whFredholmCoeff L 0 = 1 := by
  letI := whWindowMeasure_finite L
  simp [whFredholmCoeff, whKernelMinor, Matrix.det_isEmpty, whCubeMeasure, Measure.real,
    integral_const]

theorem whSectionFredholmCoeff_zero (L : ℝ) (N : ℕ) : whSectionFredholmCoeff L N 0 = 1 := by
  letI := whWindowMeasure_finite L
  simp [whSectionFredholmCoeff, whSectionKernelMinor, Matrix.det_isEmpty, whCubeMeasure,
    Measure.real, integral_const]

theorem whFredholmCoeff_one (L : ℝ) (hL : 0 ≤ L) : whFredholmCoeff L 1 = L/Real.pi := by
  simp [whFredholmCoeff, whKernelMinor, Matrix.det_unique, whKernelMatrix, whDensity,
    integral_const, whCubeMeasure_real_univ L hL, smul_eq_mul, div_eq_mul_inv]

end KacLimitSet2611
