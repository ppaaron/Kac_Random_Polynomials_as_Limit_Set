import KacLimitSet2611.PairedNoiseMoments

/-! Finite second moments of sums of independent centered variables. -/
open MeasureTheory ProbabilityTheory Finset

namespace KacLimitSet2611

theorem memLp_finite_sum_two {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h₂ : ∀ i, MemLp (X i) 2 μ) (s : Finset ι) :
    MemLp (fun ω => ∑ i∈s, X i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h₂ i).add ih

theorem integral_finite_sum_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h₁ : ∀ i, Integrable (X i) μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = 0) (s : Finset ι) :
    (∫ ω, ∑ i∈s, X i ω ∂μ) = 0 := by
  rw [integral_finset_sum s (fun i _ => h₁ i)]
  simp only [hm,Finset.sum_const_zero]

theorem integral_sq_finite_sum_of_centered_independent {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h₂ : ∀ i, MemLp (X i) 2 μ) (hm : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hi : iIndepFun X μ) (s : Finset ι) :
    (∫ ω, (∑ i∈s, X i ω)^2 ∂μ) = ∑ i∈s, ∫ ω, (X i ω)^2 ∂μ := by
  have hS := memLp_finite_sum_two h₂ s
  have hMean := integral_finite_sum_eq_zero (fun i => (h₂ i).integrable (by norm_num)) hm s
  let S : Ω → ℝ := ∑ i∈s, X i
  have he (ω : Ω) : S ω = ∑ i∈s, X i ω := Finset.sum_apply _ _ _
  have heq : S=(fun ω => ∑ i∈s, X i ω) := funext he
  have hSLp : MemLp S 2 μ := heq.symm ▸ hS
  have hSM : (∫ ω, S ω ∂μ)=0 := by simpa only [he] using hMean
  have h := IndepFun.variance_sum (s:=s) (fun i _ => h₂ i)
    (fun i _ j _ hij => hi.indepFun hij)
  change variance S μ = _ at h
  rw [variance_of_integral_eq_zero hSLp.aemeasurable hSM] at h
  simp only [he] at h
  exact h.trans (Finset.sum_congr rfl (fun i _ => variance_of_integral_eq_zero (h₂ i).aemeasurable (hm i)))

end KacLimitSet2611

