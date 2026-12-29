import KacLimitSet2611.GaussianPressureDerivLimit
import KacLimitSet2611.ExponentialTiltEntropy
import KacLimitSet2611.KacCriticalVariational

/-! Gibbs interpretation of the critical zero density. The tilt is
applied to the count on [0,L], and the entropy is the KL divergence
of the tilted law relative to the Gaussian coefficient law. -/
open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianZeroTilt (L s : ℝ) : Measure (ℕ → ℝ) :=
  gaussianCoefficientMeasure.tilted (fun ω => s*gaussianZeroCount L ω)

theorem gaussianZeroTilt_probability_and_entropy_finite (L s : ℝ) :
    IsProbabilityMeasure (gaussianZeroTilt L s) ∧
      klDiv (gaussianZeroTilt L s) gaussianCoefficientMeasure ≠ ⊤ := by
  obtain ⟨hQ,_,hKL,_⟩ := exponentialTilt_cgf_mean_and_entropy
    (gaussianZeroCount_interior_integrableExpSet L s)
  exact ⟨hQ,hKL⟩

theorem gaussianZeroTilt_mean_div_length (L s : ℝ) :
    (∫ ω, gaussianZeroCount L ω/L ∂gaussianZeroTilt L s)=
      deriv (gaussianFinitePressure L) s := by
  obtain ⟨_,hm,_,_⟩ := exponentialTilt_cgf_mean_and_entropy
    (gaussianZeroCount_interior_integrableExpSet L s)
  unfold gaussianZeroTilt
  rw [integral_div,hm,(hasDerivAt_gaussianFinitePressure L s).deriv]

theorem gaussianZeroTilt_entropy_div_length (L s : ℝ) :
    (klDiv (gaussianZeroTilt L s) gaussianCoefficientMeasure).toReal/L=
      s*deriv (gaussianFinitePressure L) s-gaussianFinitePressure L s := by
  obtain ⟨_,_,_,he⟩ := exponentialTilt_cgf_mean_and_entropy
    (gaussianZeroCount_interior_integrableExpSet L s)
  unfold gaussianZeroTilt
  rw [he,(hasDerivAt_gaussianFinitePressure L s).deriv,gaussianFinitePressure,sub_div,mul_div_assoc]

theorem gaussianZeroTilt_critical_mean_and_entropy :
    Tendsto (fun L : ℝ => ∫ ω, gaussianZeroCount L ω/L ∂gaussianZeroTilt L kacCriticalTilt)
      atTop (𝓝 kacCriticalLevel) ∧
    Tendsto (fun L : ℝ =>
      (klDiv (gaussianZeroTilt L kacCriticalTilt) gaussianCoefficientMeasure).toReal/L)
      atTop (𝓝 1) := by
  have h := tendsto_deriv_gaussianFinitePressure kacCriticalTilt_spec.1
  constructor
  · exact h.congr (fun L => (gaussianZeroTilt_mean_div_length L _).symm)
  · have ht := (h.const_mul kacCriticalTilt).sub
      (tendsto_gaussianZeroCount_cgf_positive kacCriticalTilt kacCriticalTilt_spec.1.le)
    change Tendsto (fun L : ℝ =>
      kacCriticalTilt*deriv (gaussianFinitePressure L) kacCriticalTilt-gaussianFinitePressure L kacCriticalTilt)
      atTop (𝓝 (kacTiltCost kacCriticalTilt)) at ht
    rw [kacCriticalTilt_spec.2] at ht
    exact ht.congr (fun L => (gaussianZeroTilt_entropy_div_length L _).symm)

end KacLimitSet2611
