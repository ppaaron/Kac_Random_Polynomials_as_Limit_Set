import KacLimitSet2611.IndependentCenteredSums
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem finite_centered_real_form_second_moment {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hMean : ∀ i, (∫ ω, X i ω ∂ P) = 0)
    (hSecond : ∀ i, (∫ ω, (X i ω)^2 ∂ P) = 1) (hInd : iIndepFun X P)
    (a : ι → ℝ) (S : Finset ι) :
    Integrable (fun ω => (∑ i ∈ S, a i*X i ω)^2) P ∧
      (∫ ω, (∑ i ∈ S, a i*X i ω)^2 ∂ P) = ∑ i ∈ S, (a i)^2 := by
  have hAX (i : ι) : MemLp (fun ω => a i*X i ω) 2 P := (hX i).const_mul _
  have hAMean (i : ι) : (∫ ω, a i*X i ω ∂ P) = 0 := by rw [integral_const_mul,hMean i,mul_zero]
  have hASecond (i : ι) : (∫ ω, (a i*X i ω)^2 ∂ P) = (a i)^2 := by
    simp only [mul_pow,integral_const_mul,hSecond i,mul_one]
  have hAI := hInd.comp (fun i x => a i*x) (fun _ => measurable_const.mul measurable_id)
  refine ⟨(KacLimitSet2611.memLp_finite_sum_two hAX S).integrable_sq,?_⟩
  rw [KacLimitSet2611.integral_sq_finite_sum_of_centered_independent hAX hAMean hAI S]
  exact sum_congr rfl (fun i _ => hASecond i)

theorem finite_centered_complex_form_second_moment {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hMean : ∀ i, (∫ ω, X i ω ∂ P) = 0)
    (hSecond : ∀ i, (∫ ω, (X i ω)^2 ∂ P) = 1) (hInd : iIndepFun X P)
    (a : ι → ℂ) (S : Finset ι) :
    Integrable (fun ω => ‖∑ i ∈ S, a i*(X i ω : ℂ)‖^2) P ∧
      (∫ ω, ‖∑ i ∈ S, a i*(X i ω : ℂ)‖^2 ∂ P) = ∑ i ∈ S, ‖a i‖^2 := by
  have hRe := finite_centered_real_form_second_moment hX hMean hSecond hInd (fun i => (a i).re) S
  have hIm := finite_centered_real_form_second_moment hX hMean hSecond hInd (fun i => (a i).im) S
  have hIdentity (ω : Ω) : ‖∑ i ∈ S, a i*(X i ω : ℂ)‖^2 =
      (∑ i ∈ S, (a i).re*X i ω)^2+(∑ i ∈ S, (a i).im*X i ω)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    ring
  refine ⟨(hRe.1.add hIm.1).congr (Filter.Eventually.of_forall (fun ω => (hIdentity ω).symm)),?_⟩
  simp only [hIdentity]
  rw [integral_add hRe.1 hIm.1,hRe.2,hIm.2,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

end KacSecondMomentLimitSet
