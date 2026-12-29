import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The standard normal CDF has a global upper slope and explicit
positive lower slopes on bounded intervals. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KacLimitSet2611

theorem cdf_sub_eq_measureReal_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) :
    cdf μ y-cdf μ x=μ.real (Ioc x y) := by
  have hU : Iic x∪Ioc x y=Iic y := by
    ext t
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · exact fun h => h.elim (fun h => h.trans hxy) And.right
    · intro h
      exact (le_or_gt t x).elim Or.inl (fun hz => Or.inr ⟨hz,h⟩)
  have hD : Disjoint (Iic x) (Ioc x y) := by
    rw [Set.disjoint_left]
    intro z hz h
    exact (not_lt_of_ge hz) h.1
  have h := measureReal_union (μ:=μ) hD measurableSet_Ioc
  rw [hU] at h
  rw [cdf_eq_real,cdf_eq_real,h]
  ring

noncomputable def standardGaussianDensityPeak : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem standardGaussianDensityPeak_pos : 0 < standardGaussianDensityPeak := by
  unfold standardGaussianDensityPeak
  positivity

theorem gaussianPDFReal_standard_eq (x : ℝ) :
    gaussianPDFReal 0 1 x=standardGaussianDensityPeak*Real.exp (-x^2/2) := by
  simp [gaussianPDFReal_def,standardGaussianDensityPeak]

theorem gaussianPDFReal_standard_le_peak (x : ℝ) :
    gaussianPDFReal 0 1 x≤standardGaussianDensityPeak := by
  rw [gaussianPDFReal_standard_eq]
  have h : Real.exp (-x^2/2)≤1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h standardGaussianDensityPeak_pos.le

theorem gaussianPDFReal_standard_lower_of_mem_Icc {x R : ℝ} (hx : x∈Icc (-R) R) :
    standardGaussianDensityPeak*Real.exp (-R^2/2)≤gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_standard_eq]
  apply mul_le_mul_of_nonneg_left _ standardGaussianDensityPeak_pos.le
  apply Real.exp_le_exp.mpr
  have h := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  rw [sq_abs] at h
  linarith only [h]

theorem cdf_standardGaussian_sub_le {x y : ℝ} (hxy : x ≤ y) :
    cdf (gaussianReal 0 1) y-cdf (gaussianReal 0 1) x≤standardGaussianDensityPeak*(y-x) := by
  rw [cdf_sub_eq_measureReal_Ioc hxy,measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero]
  have hI : Integrable (gaussianPDFReal 0 1) (volume.restrict (Ioc x y)) :=
    (integrable_gaussianPDFReal _ _).restrict
  have hNon : 0≤ ∫ z in Ioc x y,gaussianPDFReal 0 1 z :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [ENNReal.toReal_ofReal hNon]
  haveI : IsFiniteMeasure (volume.restrict (Ioc x y)) :=
    ⟨by simp [Measure.restrict_apply,Real.volume_Ioc]⟩
  refine (integral_mono hI (integrable_const _) gaussianPDFReal_standard_le_peak).trans_eq ?_
  rw [integral_const,smul_eq_mul,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_real_Ioc_of_le hxy,mul_comm]

theorem cdf_standardGaussian_sub_ge {R x y : ℝ}
    (hx : x∈Icc (-R) R) (hy : y∈Icc (-R) R) (hxy : x ≤ y) :
    (standardGaussianDensityPeak*Real.exp (-R^2/2))*(y-x)≤
      cdf (gaussianReal 0 1) y-cdf (gaussianReal 0 1) x := by
  rw [cdf_sub_eq_measureReal_Ioc hxy,measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero]
  have hNon : 0≤ ∫ z in Ioc x y,gaussianPDFReal 0 1 z :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [ENNReal.toReal_ofReal hNon]
  have hI : Integrable (gaussianPDFReal 0 1) (volume.restrict (Ioc x y)) :=
    (integrable_gaussianPDFReal _ _).restrict
  haveI : IsFiniteMeasure (volume.restrict (Ioc x y)) :=
    ⟨by simp [Measure.restrict_apply,Real.volume_Ioc]⟩
  let D := standardGaussianDensityPeak*Real.exp (-R^2/2)
  have he : (∫ _z : ℝ,D ∂volume.restrict (Ioc x y))=D*(y-x) := by
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_real_Ioc_of_le hxy,mul_comm]
  change D*(y-x)≤_
  rw [←he]
  apply integral_mono_ae (integrable_const _) hI
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact gaussianPDFReal_standard_lower_of_mem_Icc
    ⟨hx.1.trans hz.1.le,hz.2.trans hy.2⟩

theorem continuous_cdf_standardGaussian :
    Continuous (cdf (gaussianReal 0 1) : ℝ → ℝ) := by
  let D : ℝ≥0 := ⟨standardGaussianDensityPeak,standardGaussianDensityPeak_pos.le⟩
  apply (show LipschitzWith D (cdf (gaussianReal 0 1)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  change |cdf (gaussianReal 0 1) x-cdf (gaussianReal 0 1) y|≤standardGaussianDensityPeak*|x-y|
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y,abs_sub_comm (cdf _ x) (cdf _ y),
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ h))]
    exact cdf_standardGaussian_sub_le h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ h))]
    exact cdf_standardGaussian_sub_le h

end KacLimitSet2611

