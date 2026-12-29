import KacLimitSet2611.KacWeakMomentLowerLimits

/-! Undo the variance normalization in the manuscript's lower limits. -/
open Filter MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem normalizedRootCount_scale_coefficients (ξ : ℕ → ℝ) {a : ℝ} (ha : a≠0)
    (A : Set ℝ) :
    normalizedRootCount (fun j => a*ξ j) A = normalizedRootCount ξ A := by
  funext n
  have hP : kacPolynomial (fun j => a*ξ j) n = Polynomial.C a*kacPolynomial ξ n := by
    simp only [kacPolynomial,Finset.mul_sum,Polynomial.C_mul,mul_assoc]
  simp only [normalizedRootCount,hP,realRootCount,Polynomial.roots_C_mul _ ha]

/-- Scale a centered coefficient law to unit variance and pull back
any almost-sure assertion invariant under a nonzero rescaling. -/
theorem iidKac_ae_of_variance_rescaling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : 0 < ∫ x : ℝ,x^2 ∂ν)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν)
    {P : (ℕ → ℝ) → Prop}
    (hP : ∀ {a : ℝ}, a≠0 → ∀ ξ, P (fun j => a*ξ j) → P ξ)
    (hUnit : ∀ (ν₁ : Measure ℝ) [IsProbabilityMeasure ν₁],
      (∫ x : ℝ,x ∂ν₁)=0 → (∫ x : ℝ,x^2 ∂ν₁)=1 →
      Integrable (fun x : ℝ => |x|^(2+δ)) ν₁ →
        ∀ᵐ ξ ∂iidCoefficientMeasure ν₁, P ξ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, P ξ := by
  let v := ∫ x : ℝ,x^2 ∂ν
  let a := (Real.sqrt v)⁻¹
  have ha : 0<a := inv_pos.mpr (Real.sqrt_pos_of_pos hsq)
  let f (x : ℝ) := a*x
  have hf : Measurable f := measurable_const.mul measurable_id
  let ν₁ := ν.map f
  letI : IsProbabilityMeasure ν₁ := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hm₁ : (∫ x : ℝ,x ∂ν₁)=0 := by
    change (∫ x : ℝ,x ∂(ν.map f))=0
    rw [integral_map (f:=fun x : ℝ => x) hf.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x : ℝ,a*x ∂ν)=0
    rw [integral_const_mul,hme,mul_zero]
  have hv₁ : (∫ x : ℝ,x^2 ∂ν₁)=1 := by
    change (∫ x : ℝ,x^2 ∂(ν.map f))=1
    rw [integral_map (f:=fun x : ℝ => x^2) hf.aemeasurable (by fun_prop)]
    change (∫ x : ℝ,(a*x)^2 ∂ν)=1
    simp_rw [mul_pow]
    rw [integral_const_mul,show a^2=v⁻¹ by
      dsimp [a]; rw [inv_pow,Real.sq_sqrt hsq.le]]
    change v⁻¹*v=1
    exact inv_mul_cancel₀ hsq.ne'
  have hMeas : Measurable (fun x : ℝ => |x|^(2+δ)) :=
    (Real.continuous_rpow_const (by positivity : (0:ℝ)≤2+δ)).measurable.comp measurable_id.abs
  have hM₁ : Integrable (fun x : ℝ => |x|^(2+δ)) ν₁ := by
    change Integrable _ (ν.map f)
    rw [integrable_map_measure hMeas.aestronglyMeasurable hf.aemeasurable]
    have hEq : (fun x : ℝ => |a*x|^(2+δ)) =
        (fun x : ℝ => a^(2+δ)*|x|^(2+δ)) := by
      funext x
      rw [abs_mul,abs_of_pos ha,Real.mul_rpow ha.le (abs_nonneg _)]
    change Integrable (fun x : ℝ => |a*x|^(2+δ)) ν
    rw [hEq]
    exact hMoment.const_mul _
  let F (ξ : ℕ → ℝ) (j : ℕ) := f (ξ j)
  have hF : MeasurePreserving F (iidCoefficientMeasure ν) (iidCoefficientMeasure ν₁) := by
    apply measurePreserving_iidCoefficientPaths
    · exact fun j => hf.comp (measurable_pi_apply j)
    · exact (iidCoefficient_independent ν).comp (fun _ => f) (fun _ => hf)
    · intro j
      change (iidCoefficientMeasure ν).map (f ∘ fun ξ : ℕ → ℝ => ξ j)=ν₁
      rw [← Measure.map_map hf (measurable_pi_apply j),(iidCoefficient_hasLaw ν j).map_eq]
  filter_upwards [hF.quasiMeasurePreserving.ae (hUnit ν₁ hm₁ hv₁ hM₁)] with ξ h
  exact hP ha.ne' ξ h

/-- Both almost-sure lower limits for any centered nondegenerate coefficient
law of finite absolute moment \(2+\delta\). -/
theorem iidKac_liminf_eq_of_finite_absolute_moment_of_positive_second_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : 0 < ∫ x : ℝ,x^2 ∂ν)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      liminf (normalizedRootCount ξ univ) atTop=1/Real.pi ∧
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop=0 := by
  refine iidKac_ae_of_variance_rescaling hme hsq hδ hMoment ?_ ?_
  · intro a ha ξ h
    simpa only [normalizedRootCount_scale_coefficients ξ ha] using h
  · intro ν₁ _ hm₁ hv₁ hM₁
    exact iidKac_liminf_eq_of_finite_absolute_moment hm₁ hv₁ hδ hM₁

end KacLimitSet2611
