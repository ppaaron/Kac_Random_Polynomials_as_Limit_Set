import KacLimitSet2611.FiniteWeightedExponentialBound

set_option autoImplicit false

/-! A finite-product exponential budget used in Lemma B.10.
The coefficient-tail estimates needed to instantiate its inputs are explicit. -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem independent_exponential_budget
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ι → Ω → ℝ} (hind : iIndepFun W P) (hm : ∀ i, Measurable (W i))
    (S : Finset ι) (θ : ℝ) (a : ι → ℝ)
    (hI : ∀ i ∈ S, Integrable (fun ω => Real.exp (θ * W i ω)) P)
    (hM : ∀ i ∈ S, mgf (W i) P θ ≤ 1 + a i) :
    Integrable (fun ω => Real.exp (θ * ∑ i ∈ S, W i ω)) P ∧
      (∫ ω, Real.exp (θ * ∑ i ∈ S, W i ω) ∂P) ≤ Real.exp (∑ i ∈ S, a i) := by
  have hI' := hind.integrable_exp_mul_sum hm hI
  have hprod : mgf (∑ i ∈ S, W i) P θ = ∏ i ∈ S, mgf (W i) P θ :=
    hind.mgf_sum hm S
  refine ⟨by simpa only [Finset.sum_apply] using hI', ?_⟩
  change mgf (fun ω => ∑ i ∈ S, W i ω) P θ ≤ _
  have he : (fun ω => ∑ i ∈ S, W i ω) = ∑ i ∈ S, W i := by
    funext ω
    simp only [Finset.sum_apply]
  rw [he, hprod]
  calc
    _ ≤ ∏ i ∈ S, Real.exp (a i) := Finset.prod_le_prod
      (fun i _ => integral_nonneg (fun _ => (Real.exp_pos _).le))
      (fun i hi => (hM i hi).trans (by simpa only [add_comm] using Real.add_one_le_exp (a i)))
    _ = _ := (Real.exp_sum _ _).symm

end KacFiniteMomentLimitSet
