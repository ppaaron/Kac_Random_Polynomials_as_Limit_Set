import KacLimitSet2611.WienerHopfL2

/-! Exact total L2 energy of the sech feature family on a finite interval.
This is an infinite series identity, obtained by dominated convergence. -/

open MeasureTheory Filter Finset Set
open scoped Topology

namespace KacLimitSet2611

theorem memLp_sechFeature {μ : Measure ℝ} [IsFiniteMeasure μ] (n : ℕ) :
    MemLp (sechFeature n) 2 μ := by
  apply MemLp.of_bound (continuous_sechFeature n).aestronglyMeasurable 1
  exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using abs_sechFeature_le_one n x)

theorem integral_sechSection_diag {μ : Measure ℝ} [IsFiniteMeasure μ] (N : ℕ) :
    (∫ x, sechSection N x x ∂μ) = ∑ n ∈ range N, ∫ x, (sechFeature n x)^2 ∂μ := by
  simp only [sechSection, ← pow_two]
  exact integral_finset_sum _ (fun n _ => (memLp_sechFeature n).integrable_sq)

theorem hasSum_sechFeature_energy (μ : Measure ℝ) [IsFiniteMeasure μ] :
    HasSum (fun n => ∫ x, (sechFeature n x)^2 ∂μ) (μ.real univ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => integral_nonneg (fun x => sq_nonneg _)) _).mpr
  have hd : Tendsto (fun N => ∫ x, sechSection N x x ∂μ) atTop
      (𝓝 (∫ x, (1:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ))
    · intro N
      exact ((continuous_sechSection_pair N).comp
        (continuous_id.prodMk continuous_id)).aestronglyMeasurable
    · exact integrable_const 1
    · intro N
      exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using sechSection_abs_le_one N x x)
    · exact ae_of_all _ (fun x => by
        simpa only [sub_self, Real.cosh_zero, inv_one] using tendsto_sechSection x x)
  simpa only [integral_sechSection_diag, integral_const, smul_eq_mul, mul_one] using hd

theorem whWindowMeasure_real_univ (L : ℝ) (hL : 0 ≤ L) :
    (whWindowMeasure L).real univ = L := by
  simp only [Measure.real, whWindowMeasure, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal hL]

noncomputable def whFeatureL2 (L : ℝ) (n : ℕ) : Lp ℝ 2 (whWindowMeasure L) := by
  letI := whWindowMeasure_finite L
  exact (memLp_sechFeature n).toLp (sechFeature n)

theorem whFeatureL2_ae (L : ℝ) (n : ℕ) :
    whFeatureL2 L n =ᵐ[whWindowMeasure L] sechFeature n := by
  letI := whWindowMeasure_finite L
  exact MemLp.coeFn_toLp _

theorem whFeatureL2_norm_sq (L : ℝ) (n : ℕ) :
    ‖whFeatureL2 L n‖^2 = ∫ x, (sechFeature n x)^2 ∂whWindowMeasure L := by
  rw [← integral_sq_L2]
  apply integral_congr_ae
  filter_upwards [whFeatureL2_ae L n] with x hx
  rw [hx]

theorem whFeatureL2_inner (L : ℝ) (n : ℕ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    inner ℝ (whFeatureL2 L n) f = ∫ x, sechFeature n x * f x ∂whWindowMeasure L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [whFeatureL2_ae L n] with x hx
  rw [hx]
  exact RCLike.inner_apply' _ _

/-- All feature energies sum exactly to the interval length. -/
theorem hasSum_whFeatureL2_energy (L : ℝ) (hL : 0 ≤ L) :
    HasSum (fun n => ‖whFeatureL2 L n‖^2) L := by
  letI := whWindowMeasure_finite L
  simpa only [whFeatureL2_norm_sq, whWindowMeasure_real_univ L hL]
    using hasSum_sechFeature_energy (whWindowMeasure L)

theorem summable_whFeatureL2_energy (L : ℝ) :
    Summable (fun n => ‖whFeatureL2 L n‖^2) := by
  letI := whWindowMeasure_finite L
  simpa only [whFeatureL2_norm_sq] using (hasSum_sechFeature_energy (whWindowMeasure L)).summable

end KacLimitSet2611
