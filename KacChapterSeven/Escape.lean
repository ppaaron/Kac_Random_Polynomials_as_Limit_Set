import KacChapterSeven.Divergence
import KacChapterSeven.Laws
import KacLimitSet2611.ExponentialCoefficientLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def scaledSum (m : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  (√m)⁻¹ * ∑ k ∈ Finset.range m, ξ k

theorem measurable_scaledSum (m : ℕ) : Measurable (scaledSum m) := by
  unfold scaledSum
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))

def scaledSumLaw (ν : Measure ℝ) (m : ℕ) : Measure ℝ :=
  (iidCoefficientMeasure ν).map (scaledSum m)

theorem scaledSum_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (scaledSumLaw ν m) :=
  Measure.isProbabilityMeasure_map (measurable_scaledSum m).aemeasurable

theorem scaledSum_fourier {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hinf : ¬ Integrable (fun x : ℝ => x^2) ν) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun m => charFun (scaledSumLaw ν m) t) atTop (𝓝 0) := by
  apply (powered_char_tendsto_zero hinf ht).congr
  intro m
  unfold scaledSumLaw scaledSum
  rw [charFun_inv_sqrt_mul_sum (iidCoefficient_independent ν)
    (fun i => (iidCoefficient_hasLaw ν i).identDistrib (iidCoefficient_hasLaw ν 0)),
    (iidCoefficient_hasLaw ν 0).map_eq]

/-- The Gaussian kernel converts pointwise characteristic function decay
away from the origin into an estimate on every bounded interval. -/
theorem gaussian_kernel_identity (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ x : ℝ, Real.exp (-x^2 / 2) ∂μ) =
      ∫ t, (charFun μ t).re ∂gaussianReal 0 1 := by
  have hgauss (x : ℝ) : Real.exp (-x^2 / 2) = ∫ t, Real.cos (x*t) ∂gaussianReal 0 1 := by
    rw [← real_char_integral, charFun_gaussianReal]
    rw [← Complex.ofReal_re (Real.exp _), Complex.ofReal_exp]
    simp [neg_div]
  simp_rw [hgauss, real_char_integral]
  rw [integral_integral_swap]
  · simp_rw [mul_comm]
  · exact Integrable.of_bound (by unfold Function.uncurry; fun_prop) 1
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)

theorem gaussian_kernel_limit {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hinf : ¬ Integrable (fun x : ℝ => x^2) ν) :
    Tendsto (fun m => ∫ x : ℝ, Real.exp (-x^2/2) ∂scaledSumLaw ν m) atTop (𝓝 0) := by
  letI := scaledSum_probability ν
  simp_rw [gaussian_kernel_identity]
  have hne : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
    rw [ae_iff]
    simpa using (gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1:NNReal) ≠ 0))
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  have hpt : ∀ᵐ t ∂gaussianReal 0 1,
      Tendsto (fun m => (charFun (scaledSumLaw ν m) t).re) atTop (𝓝 0) := by
    filter_upwards [hne] with t ht
    exact Complex.continuous_re.continuousAt.tendsto.comp (scaledSum_fourier hinf ht)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ : ℝ => (1:ℝ)) (fun m => by fun_prop) (integrable_const _)
    (fun m => ae_of_all _ fun t => (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)) hpt

theorem kernel_small_ball (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℝ) :
    μ.real {x : ℝ | |x| ≤ K} ≤ (∫ x : ℝ, Real.exp (-x^2/2) ∂μ) / Real.exp (-K^2/2) := by
  have hm : MeasurableSet {x : ℝ | |x| ≤ K} := measurableSet_le (by fun_prop) measurable_const
  have hi : Integrable (fun x : ℝ => Real.exp (-x^2/2)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [sq_nonneg x])
  rw [le_div_iff₀ (Real.exp_pos _), ← smul_eq_mul, ← integral_indicator_const _ hm]
  apply integral_mono ((integrable_const _).indicator hm) hi
  intro x
  by_cases h : |x| ≤ K
  · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ K} from h), Real.exp_le_exp]
    nlinarith [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) h 2]
  · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ K} from h)]
    exact (Real.exp_pos _).le

/-- Section 7 and the opening paragraph of Appendix C. No assumption of
integrability, centring or existence of a density is needed. -/
theorem escape_in_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hinf : ¬ Integrable (fun x : ℝ => x^2) ν) (K : ℝ) :
    Tendsto (fun m => (iidCoefficientMeasure ν).real {ξ | |scaledSum m ξ| ≤ K})
      atTop (𝓝 0) := by
  letI := scaledSum_probability ν
  have h := (gaussian_kernel_limit hinf).div_const (Real.exp (-K^2/2))
  rw [zero_div] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) h
  have hm : MeasurableSet {x : ℝ | |x| ≤ K} := measurableSet_le (by fun_prop) measurable_const
  have hb := kernel_small_ball (scaledSumLaw ν m) K
  rwa [measureReal_def, scaledSumLaw, Measure.map_apply (measurable_scaledSum m) hm] at hb

theorem heavyLaw_escape {ν : Measure ℝ} (h : HeavyLaw ν) (K : ℝ) :
    Tendsto (fun m => (iidCoefficientMeasure ν).real {ξ | |scaledSum m ξ| ≤ K})
      atTop (𝓝 0) := by
  letI := h.1
  exact escape_in_probability h.2.2.2.2 K

end KacChapterSeven
