import KacLimitSet2611.KacPairedLindleyRecurrence
import KacLimitSet2611.KacFiniteExponentialMomentInnerLaw

/-! The exterior lower limit for the \(2+\delta\) moment model, and both
lower limits when the inner strong law has been verified. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

/-- A single coefficient path almost surely admits an increasing sequence
of odd indices with nonzero polynomials and no real roots outside [-1,1]. -/
theorem iidKac_ae_odd_no_exterior_root_subsequence_of_finite_absolute_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hme : (∫ x : ℝ, x ∂ν)=0) (hsq : (∫ x : ℝ, x^2 ∂ν)=1)
    {δ : ℝ} (hδ : 0 < δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, Odd (φ k) ∧ kacPolynomial ξ (φ k) ≠ 0 ∧
        ∀ x : ℝ, 1 < |x| → ¬ (kacPolynomial ξ (φ k)).IsRoot x := by
  let μ := iidCoefficientMeasure ν
  let X := fun (n : ℕ) (ξ : ℕ → ℝ) => ξ n
  have hm (n : ℕ) : Measurable (X n) := measurable_pi_apply n
  have hi : iIndepFun X μ := iidCoefficient_independent ν
  have hid (n : ℕ) : IdentDistrib (X n) (X 0) μ μ :=
    ⟨(hm n).aemeasurable, (hm 0).aemeasurable,
      (iidCoefficient_hasLaw ν n).map_eq.trans (iidCoefficient_hasLaw ν 0).map_eq.symm⟩
  have hM : (∫ ξ, X 0 ξ ∂μ)=0 :=
    ((iidCoefficient_hasLaw ν 0).integral_comp measurable_id.aestronglyMeasurable).trans hme
  have hS : (∫ ξ, (X 0 ξ)^2 ∂μ)=1 := by
    have hp : AEStronglyMeasurable (fun x : ℝ => x^2) ν := by fun_prop
    exact ((iidCoefficient_hasLaw ν 0).integral_comp hp).trans hsq
  have hA : Integrable (fun ξ => |X 0 ξ|^(2+δ)) μ := by
    rw [← (iidCoefficient_hasLaw ν 0).map_eq] at hMoment
    exact hMoment.comp_measurable (hm 0)
  obtain ⟨σ,hσ,hrec⟩ := ae_pairedLindley_recurrent_of_finite_absolute_moment
    hm hi hid hM hS hδ hA
  have hne := ae_exists_nonzero_of_iid hm hi hid (measure_nonzero_ne_zero_of_integral_sq_eq_one hS)
  filter_upwards [hne,hrec] with ξ hξ hret
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> norm_num [h]
  exact exists_odd_no_exterior_root_subsequence hσ0 hξ hret

theorem iidKac_exterior_liminf_eq_zero_of_finite_absolute_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hme : (∫ x : ℝ, x ∂ν)=0) (hsq : (∫ x : ℝ, x^2 ∂ν)=1)
    {δ : ℝ} (hδ : 0 < δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 := by
  filter_upwards [iidKac_ae_odd_no_exterior_root_subsequence_of_finite_absolute_moment
    hme hsq hδ hMoment] with ξ hξ
  obtain ⟨φ,hφ,hprops⟩ := hξ
  apply liminf_eq_zero_of_nonneg_subsequence_zero
    (Eventually.of_forall (normalizedRootCount_nonneg ξ {x | 1 < |x|})) hφ
  intro k
  have hzero := realRootCount_eq_zero_of_no_roots (A:={x : ℝ | 1 < |x|}) (hprops k).2.2
  simp only [normalizedRootCount,hzero,Nat.cast_zero,zero_div]

theorem iidKac_liminf_eq_of_finite_absolute_moment_of_inner_strong_law
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hme : (∫ x : ℝ, x ∂ν)=0) (hsq : (∫ x : ℝ, x^2 ∂ν)=1)
    {δ : ℝ} (hδ : 0 < δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν)
    (hInner : ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1) 1)) atTop (𝓝 (1/Real.pi))) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      liminf (normalizedRootCount ξ univ) atTop = 1/Real.pi ∧
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 := by
  filter_upwards [iidKac_ae_odd_no_exterior_root_subsequence_of_finite_absolute_moment
    hme hsq hδ hMoment, hInner] with ξ hξ hInnerξ
  obtain ⟨φ,hφ,hprops⟩ := hξ
  exact lower_limits_of_no_exterior_subsequence hInnerξ hφ (fun k => (hprops k).2.2)

/-- Both almost-sure lower limits in the exponential-moment case, on the
same original coefficient probability space and with distinct real roots. -/
theorem iidKac_liminf_eq_of_finite_absolute_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hme : (∫ x : ℝ, x ∂ν)=0) (hsq : (∫ x : ℝ, x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      liminf (normalizedRootCount ξ univ) atTop = 1/Real.pi ∧
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 := by
  have hInner := iidKac_ae_inner_strong_law_of_finite_absolute_exponential_moment hExp hme hsq
  obtain ⟨α,hα,h⟩ := hExp
  have hThird := integrable_abs_pow_of_abs_exp hα h 3
  have hMoment : Integrable (fun x : ℝ => |x|^(2+(1:ℝ))) ν := by
    rw [show (2:ℝ)+1 = (3:ℕ) by norm_num]
    simpa only [Real.rpow_natCast] using hThird
  exact iidKac_liminf_eq_of_finite_absolute_moment_of_inner_strong_law
    hme hsq (by norm_num : 0 < (1:ℝ)) hMoment hInner

end KacLimitSet2611

