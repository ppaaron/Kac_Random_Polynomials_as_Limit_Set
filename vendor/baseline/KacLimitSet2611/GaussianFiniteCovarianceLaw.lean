import KacLimitSet2611.GaussianFiniteLinear

/-! Finite jointly Gaussian laws are determined by the means and covariance
entries. The product law is determined by these finite laws. -/

open MeasureTheory ProbabilityTheory Finset

namespace KacLimitSet2611

theorem gaussian_finite_map_eq_of_mean_covariance {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) μ)
    (hY : HasGaussianLaw (fun ω i => Y i ω) μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = ∫ ω, Y i ω ∂μ)
    (hc : ∀ i j, covariance (X i) (X j) μ = covariance (Y i) (Y j) μ) :
    μ.map (fun ω i => X i ω) = μ.map (fun ω i => Y i ω) := by
  classical
  letI := hX.isGaussian_map
  letI := hY.isGaussian_map
  apply Measure.ext_of_charFunDual
  funext L
  rw [hX.charFunDual_map_eq L, hY.charFunDual_map_eq L]
  let c : ι → ℝ := fun i => L (Pi.single i 1)
  have hLX : L ∘ (fun ω i => X i ω) = fun ω => ∑ i, c i * X i ω :=
    funext (fun ω => real_linearForm_pi_eq_sum L (fun i => X i ω))
  have hLY : L ∘ (fun ω i => Y i ω) = fun ω => ∑ i, c i * Y i ω :=
    funext (fun ω => real_linearForm_pi_eq_sum L (fun i => Y i ω))
  have hmX (i : ι) : MemLp (fun ω => c i * X i ω) 2 μ :=
    (hX.eval i).memLp_two.const_mul _
  have hmY (i : ι) : MemLp (fun ω => c i * Y i ω) 2 μ :=
    (hY.eval i).memLp_two.const_mul _
  have hMean : (∫ ω, ∑ i, c i * X i ω ∂μ) = ∫ ω, ∑ i, c i * Y i ω ∂μ := by
    rw [integral_finset_sum _ (fun i _ => (hmX i).integrable (by norm_num)),
      integral_finset_sum _ (fun i _ => (hmY i).integrable (by norm_num))]
    simp only [integral_const_mul, hm]
  have hVariance : variance (fun ω => ∑ i, c i * X i ω) μ =
      variance (fun ω => ∑ i, c i * Y i ω) μ := by
    rw [variance_fun_sum hmX, variance_fun_sum hmY]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hc]
  rw [hLX, hLY, hMean, hVariance]

theorem gaussian_process_map_eq_of_mean_covariance {Ω T : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : T → Ω → ℝ}
    (hX : IsGaussianProcess X μ) (hY : IsGaussianProcess Y μ)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hm : ∀ t, (∫ ω, X t ω ∂μ) = ∫ ω, Y t ω ∂μ)
    (hc : ∀ s t, covariance (X s) (X t) μ = covariance (Y s) (Y t) μ) :
    μ.map (fun ω t => X t ω) = μ.map (fun ω t => Y t ω) := by
  let P (I : Finset T) : Measure (I → ℝ) := μ.map (fun ω (t : I) => X t.val ω)
  haveI (I : Finset T) : IsFiniteMeasure (P I) := inferInstance
  have hmX : Measurable (fun ω t => X t ω) := measurable_pi_lambda _ hXm
  have hmY : Measurable (fun ω t => Y t ω) := measurable_pi_lambda _ hYm
  have hres (I : Finset T) : Measurable (I.restrict (π := fun _ : T => ℝ)) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply t.val)
  have hlimX : IsProjectiveLimit (μ.map (fun ω t => X t ω)) P := by
    intro I
    rw [Measure.map_map (hres I) hmX]
    rfl
  have hlimY : IsProjectiveLimit (μ.map (fun ω t => Y t ω)) P := by
    intro I
    rw [Measure.map_map (hres I) hmY]
    exact gaussian_finite_map_eq_of_mean_covariance (hY.hasGaussianLaw I)
      (hX.hasGaussianLaw I) (fun i => (hm i.val).symm) (fun i j => (hc i.val j.val).symm)
  exact hlimX.unique hlimY

end KacLimitSet2611
