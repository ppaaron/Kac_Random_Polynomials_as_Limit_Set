import KacLimitSet2611.GaussianSechL2

/-! For every fixed real parameter, the original scalar Gaussian feature series
converges absolutely almost surely and sums to the constructed L2 process.
The almost-sure set in this statement may depend on the parameter. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace KacLimitSet2611

theorem ae_summable_norm_of_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : ℕ → Ω → ℝ) (hF : ∀ n, Integrable (F n) μ)
    (hs : Summable (fun n => ∫ ω, ‖F n ω‖ ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n => ‖F n ω‖) := by
  have hm : ∀ n, AEMeasurable (fun ω => ‖F n ω‖ₑ) μ :=
    fun n => (hF n).aestronglyMeasurable.enorm
  have ht : (∫⁻ ω, ∑' n, ‖F n ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hF _)]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with ω hω
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hω.ne

theorem gaussianCoefficient_integral_norm (n : ℕ) :
    (∫ ω, ‖gaussianCoefficient n ω‖ ∂gaussianCoefficientMeasure) =
      ∫ x : ℝ, ‖x‖ ∂gaussianReal 0 1 := by
  exact (gaussianCoefficient_hasLaw n).integral_comp (by fun_prop)

theorem summable_gaussianSech_integral_norm (u : ℝ) :
    Summable (fun n => ∫ ω, ‖sechFeature n u * gaussianCoefficient n ω‖
      ∂gaussianCoefficientMeasure) := by
  have h := (summable_abs_sechFeature u).mul_right (∫ x : ℝ, ‖x‖ ∂gaussianReal 0 1)
  simp only [norm_mul, integral_const_mul]
  simp_rw [gaussianCoefficient_integral_norm]
  simpa only [Real.norm_eq_abs] using h

theorem gaussianSechSeries_ae_absolute (u : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      Summable (fun n => ‖sechFeature n u * gaussianCoefficient n ω‖) :=
  ae_summable_norm_of_integral_norm _
    (fun n => (gaussianCoefficient_gaussian n).integrable.const_mul _)
    (summable_gaussianSech_integral_norm u)

theorem gaussianSechSeries_ae_hasSum (u : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      HasSum (fun n => sechFeature n u * gaussianCoefficient n ω) (gaussianSechProcess u ω) := by
  obtain ⟨s, hs, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_gaussianSechPartialL2 u)).exists_seq_tendsto_ae
  filter_upwards [gaussianSechSeries_ae_absolute u, hae,
    ae_all_iff.mpr (fun N => gaussianSechPartialL2_ae N u)] with ω habs hlim he
  have hsum := habs.of_norm.hasSum
  have hp : Tendsto (fun k => ∑ n ∈ range (s k), sechFeature n u * gaussianCoefficient n ω)
      atTop (𝓝 (gaussianSechProcess u ω)) := by
    simpa only [he] using hlim
  have hh := tendsto_nhds_unique (hsum.tendsto_sum_nat.comp hs.tendsto_atTop) hp
  exact hh ▸ hsum

theorem gaussianSechProcess_ae_eq_series (u : ℝ) :
    gaussianSechProcess u =ᵐ[gaussianCoefficientMeasure]
      fun ω => ∑' n, sechFeature n u * gaussianCoefficient n ω := by
  filter_upwards [gaussianSechSeries_ae_hasSum u] with ω hω
  exact hω.tsum_eq.symm

end KacLimitSet2611
