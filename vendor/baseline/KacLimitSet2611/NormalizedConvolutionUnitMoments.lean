import KacLimitSet2611.FiniteProductBlockSum
import KacLimitSet2611.IndependentCenteredSums

/-! A normalized block sum of centered unit-variance iid variables has
mean zero and its second moment is exactly one. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset

namespace KacLimitSet2611

theorem normalizedConvolutionLaw_unit_moments
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν)=0) (hvar : (∫ x : ℝ, x^2 ∂ν)=1)
    {d : ℕ} (hd : 0 < d) :
    MemLp (id : ℝ → ℝ) 2 (normalizedConvolutionLaw ν d) ∧
      (∫ x : ℝ, x ∂normalizedConvolutionLaw ν d)=0 ∧
      (∫ x : ℝ, x^2 ∂normalizedConvolutionLaw ν d)=1 := by
  let μ := infinitePi (fun _ : Fin d => ν)
  let X (i : Fin d) (ω : Fin d → ℝ) := ω i
  have hX (i : Fin d) : HasLaw (X i) ν μ :=
    ⟨(measurable_pi_apply i).aemeasurable, infinitePi_map_eval _ _⟩
  have h1 (i : Fin d) : (∫ ω, X i ω ∂μ) = 0 :=
    ((hX i).integral_comp measurable_id.aestronglyMeasurable).trans hmean
  have h2 (i : Fin d) : (∫ ω, (X i ω)^2 ∂μ) = 1 :=
    ((hX i).integral_comp (measurable_id.pow_const (2:ℕ)).aestronglyMeasurable).trans hvar
  have hl (i : Fin d) : MemLp (X i) 2 μ := memLp_two_of_second_moment_one (measurable_pi_apply i) (h2 i)
  have hi : iIndepFun X μ := iIndepFun_infinitePi (P:=fun _ : Fin d => ν) (X:=fun _ => id)
    (fun _ => measurable_id)
  let S (ω : Fin d → ℝ) := ∑ i, X i ω
  have hs : (∫ ω, S ω ∂μ)=0 :=
    integral_finite_sum_eq_zero (fun i => (hl i).integrable (by norm_num)) h1 univ
  have hsq : (∫ ω, (S ω)^2 ∂μ)=(d:ℝ) := by
    change (∫ ω, (∑ i∈univ, X i ω)^2 ∂μ) = _
    rw [integral_sq_finite_sum_of_centered_independent hl h1 hi]
    simp [h2]
  let T : (Fin d → ℝ) → ℝ := normalizedFiniteBlockSum
  have hT : HasLaw T (normalizedConvolutionLaw ν d) μ :=
    ⟨(measurable_normalizedFiniteBlockSum d).aemeasurable,map_normalizedFiniteBlockSum ν d⟩
  have hm : (∫ x : ℝ,x ∂normalizedConvolutionLaw ν d)=0 := by
    rw [← hT.integral_comp (show AEStronglyMeasurable (fun x : ℝ => x) _ from measurable_id.aestronglyMeasurable)]
    change (∫ ω, S ω / Real.sqrt (d:ℝ) ∂μ)=0
    rw [integral_div,hs,zero_div]
  have hv : (∫ x : ℝ,x^2 ∂normalizedConvolutionLaw ν d)=1 := by
    rw [← hT.integral_comp (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop)]
    change (∫ ω, (S ω / Real.sqrt (d:ℝ))^2 ∂μ)=1
    simp only [div_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
    rw [integral_div,hsq,div_self (Nat.cast_ne_zero.mpr hd.ne')]
  exact ⟨memLp_two_of_second_moment_one measurable_id hv,hm,hv⟩

end KacLimitSet2611

