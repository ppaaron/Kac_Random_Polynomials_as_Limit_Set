import KacLimitSet2611.KacWeakSignedCoupling
import KacLimitSet2611.KacVariablePowerForwardC1
import KacLimitSet2611.KacInnerStrongLawFromCompactAndStrip
import KacLimitSet2611.KacFiniteSecondMomentCompact
import KacLimitSet2611.KacFiniteAbsoluteMomentLiminf

/-! The inner strong law and both Kac lower limits at the original finite
\(2+\delta\) moment, for distinct real roots on one coefficient path. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

private theorem eventually_uniform_power_prefix_bound {η C : ℝ}
    (hη : 0<η) (hη₁ : η≤1/2) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n+1,
      C*((j:ℝ)+1)^(1/2-η) ≤ 1*((n:ℝ)+1)^(1/2-η/2) := by
  let a := 1/2-η
  have ha : 0≤a := sub_nonneg.mpr hη₁
  have ha₁ : a≤1 := by dsimp [a]; linarith
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hP : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(η/2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < η/2 by positivity)).comp hx
  filter_upwards [hP.eventually (eventually_ge_atTop (2*C))] with n hn j hj
  let x := (n:ℝ)+1
  have hx₀ : 0<x := by dsimp [x]; positivity
  have hN : (j:ℝ)+1≤2*x := by
    have hl : (j:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_le.mpr hj
    push_cast at hl
    dsimp [x]
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) n]
  have hPow : ((j:ℝ)+1)^a ≤ 2*x^a := calc
    _ ≤ (2*x)^a := Real.rpow_le_rpow (by positivity) hN ha
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hx₀.le]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha₁
      rw [Real.rpow_one] at h
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx₀.le _)
  calc
    _ ≤ C*(2*x^a) := mul_le_mul_of_nonneg_left hPow hC.le
    _ = (2*C)*x^a := by ring
    _ ≤ x^(η/2)*x^a := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hx₀.le _)
    _ = _ := by rw [← Real.rpow_add hx₀,one_mul]; congr 1; dsimp [a]; ring

private theorem ae_inner_strong_law_of_variable_power_coupling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {η : ℝ} (hη : 0<η) (hη₁ : η≤1/2)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1)
    (X G : Ω → ℕ → ℝ) (hX : MeasurePreserving X μ (iidCoefficientMeasure ν))
    (hG : MeasurePreserving G μ gaussianCoefficientMeasure)
    (hApprox : ∀ᵐ ω ∂μ, ∃ C > (0:ℝ), ∀ n : ℕ, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference (X ω) (G ω) σ n| ≤ C*((n:ℝ)+1)^(1/2-η)) :
    ∀ᵐ ω ∂μ, Tendsto (normalizedRootCount (X ω) (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)) := by
  have hNZ := hX.quasiMeasurePreserving.ae (ae_iidCoefficient_exists_ne_zero_of_secondMoment hsq)
  have hCompact := hX.quasiMeasurePreserving.ae (iidKac_ae_compact_normalizedRootCount_tendsto_zero hsq)
  have hStrip := ae_kacForward_symmetric_integer_strip_count_comparison_at_rate X G hG
    (show 0<η/2 by positivity)
    (fun σ hσ => ae_kacForwardUnitC1Approximation_of_variable_power_prefix X G hG hη hη₁ hApprox hσ)
    hNZ
  have hEApprox : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ n+1, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference (X ω) (G ω) σ j| ≤ 1*((n:ℝ)+1)^(1/2-η/2) := by
    filter_upwards [hApprox] with ω hω
    obtain ⟨C,hC,h⟩ := hω
    filter_upwards [eventually_uniform_power_prefix_bound hη hη₁ hC] with n hn j hj σ hσ
    exact (h j σ hσ).trans (hn j hj)
  have hE := ae_kacEndpointRootCount_div_log_tendsto_zero_of_signed_power_prefix
    (fun _ : ℕ => X) (fun _ : ℕ => G) (fun _ => hG) (show 0<η/2 by positivity) hEApprox
  exact ae_kac_inner_strong_law_of_strip_comparison_and_compact_counts X G hG hStrip hE hNZ hCompact

/-- The distinct real roots in the original [-1,1] window obey the strong law
for an iid sequence with a finite absolute moment of order greater than two. -/
theorem iidKac_ae_inner_strong_law_of_finite_absolute_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hme : (∫ x : ℝ, x ∂ν)=0) (hsq : (∫ x : ℝ, x^2 ∂ν)=1)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)) := by
  let γ := min δ 1
  have hγ : 0<γ := lt_min hδ (by norm_num)
  have hintegrable : Integrable (fun x : ℝ => |x|^(2+γ)) ν :=
    integrable_abs_rpow_of_le measurable_id (by positivity)
      (add_le_add_right (min_le_left δ 1) 2) hMoment
  obtain ⟨ρ,η,hη,hη₁,μ,hμ,X,G,hX,hG,h⟩ :=
    exists_kacSignedPowerPrefixCoupling_of_fractional_moment hγ (min_le_right _ _) hintegrable hme hsq
  letI : IsProbabilityMeasure μ := hμ
  have hStrong := ae_inner_strong_law_of_variable_power_coupling hη hη₁ hsq X G hX hG h
  let F (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ (Icc (-1:ℝ) 1) n
  have hm (n : ℕ) : Measurable (F n) := measurable_normalizedRootCount_Icc n (-1) 1
  have hset : MeasurableSet {ξ : ℕ → ℝ | Tendsto (fun n => F n ξ) atTop (𝓝 (1/Real.pi))} :=
    measurableSet_tendsto_fun (f:=F) hm (g:=fun _ => 1/Real.pi) measurable_const
  have hPush := (ae_map_iff hX.measurable.aemeasurable hset).mpr hStrong
  rwa [hX.map_eq] at hPush

/-- Both lower limits in Theorem 1.1. The \(2+\delta\) moment suffices for
the inner strong law as well as almost-sure recurrence of the paired walk. -/
theorem iidKac_liminf_eq_of_finite_absolute_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hme : (∫ x : ℝ, x ∂ν)=0) (hsq : (∫ x : ℝ, x^2 ∂ν)=1)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      liminf (normalizedRootCount ξ univ) atTop = 1/Real.pi ∧
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 :=
  iidKac_liminf_eq_of_finite_absolute_moment_of_inner_strong_law hme hsq hδ hMoment
    (iidKac_ae_inner_strong_law_of_finite_absolute_moment hme hsq hδ hMoment)

end KacLimitSet2611

