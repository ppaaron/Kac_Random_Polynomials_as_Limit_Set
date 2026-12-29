import KacLimitSet2611.NormalizedConvolutionLaw
import KacLimitSet2611.KacLocalExponentialMoments
import KacLimitSet2611.FiniteWeightedExponentialBound

/-! Uniform exponential and fourth moments for normalized coefficient block sums. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem exists_uniform_normalizedConvolutionLaw_abs_exp
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x, x ∂ν) = 0) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ n > (0:ℕ),
      Integrable (fun x => Real.exp (a * |x|)) (normalizedConvolutionLaw ν n) ∧
      (∫ x, Real.exp (a * |x|) ∂normalizedConvolutionLaw ν n) ≤ B := by
  obtain ⟨A,hA,a,ha,hmgf⟩ := exists_coefficient_local_quadratic_mgf hExp hmean
  refine ⟨a,ha,2 * Real.exp (A*a^2),by positivity,?_⟩
  intro n hn
  let μ := iidCoefficientMeasure ν
  let ξ (i : ℕ) (ω : ℕ → ℝ) := ω i
  have hm (i : ℕ) : Measurable (ξ i) := measurable_pi_apply i
  have hi : iIndepFun ξ μ := iidCoefficient_independent ν
  have hLaw (i : ℕ) : μ.map (ξ i) = ν := (iidCoefficient_hasLaw ν i).map_eq
  have hcoord (i : ℕ) (t : ℝ) (ht : |t| ≤ a) :
      Integrable (fun ω => Real.exp (t*ξ i ω)) μ ∧
        mgf (ξ i) μ t ≤ Real.exp (A*t^2) := by
    have hf : Measurable (fun x : ℝ => Real.exp (t*x)) := by fun_prop
    change Integrable ((fun x : ℝ => Real.exp (t*x)) ∘ ξ i) μ ∧ _
    rw [← integrable_map_measure hf.aestronglyMeasurable (hm i).aemeasurable,hLaw i]
    refine ⟨(hmgf t ht).1,?_⟩
    unfold mgf
    rw [← integral_map (hm i).aemeasurable hf.aestronglyMeasurable,hLaw i]
    exact (hmgf t ht).2
  let N := Real.sqrt (n:ℝ)
  let S (ω : ℕ → ℝ) := ∑ i ∈ range n, ξ i ω
  let T (ω : ℕ → ℝ) := ∑ i ∈ range n, (1/N)*ξ i ω
  have hN : 0 < N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hNN : N^2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hw : ∑ _i ∈ range n, (1/N)^2 ≤ (1:ℝ)^2 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_pow,one_pow,hNN]
    rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')]
  have h := weightedSum_abs_exp_integral_le hi hm hA.le (show 0 ≤ (1:ℝ) by norm_num)
    ha.le hcoord (range n) (fun _ => 1/N) hw (by simp)
  change Integrable (fun ω => Real.exp (a*|T ω|)) μ ∧
    (∫ ω, Real.exp (a*|T ω|) ∂μ) ≤ 2*Real.exp (A*a^2*1^2) at h
  have hT : T = (fun z : ℝ => z / N) ∘ S := by
    funext ω
    simp only [T,Function.comp_apply,S,← Finset.mul_sum]
    ring
  have hS : Measurable S := Finset.measurable_sum _ (fun i _ => hm i)
  have hDIV : Measurable (fun x : ℝ => x/N) := by fun_prop
  have hTm : Measurable T := hT ▸ hDIV.comp hS
  have hmap : μ.map T = normalizedConvolutionLaw ν n := by
    rw [hT,← Measure.map_map hDIV hS]
    have hh : μ.map S = realConvolutionPower ν n := map_sum_range_eq_realConvolutionPower ξ hm hi hLaw n
    rw [hh]
    rfl
  have hg : Measurable (fun x : ℝ => Real.exp (a*|x|)) := by fun_prop
  simpa only [← hmap,integrable_map_measure hg.aestronglyMeasurable hTm.aemeasurable,
    integral_map hTm.aemeasurable hg.aestronglyMeasurable,Function.comp_apply,one_pow,mul_one] using h

theorem exists_uniform_normalizedConvolutionLaw_fourth
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x, x ∂ν) = 0) :
    ∃ B > (0:ℝ), ∀ n > (0:ℕ), Integrable (fun x => x^4) (normalizedConvolutionLaw ν n) ∧
      (∫ x, x^4 ∂normalizedConvolutionLaw ν n) ≤ B := by
  obtain ⟨a,ha,B,hB,h⟩ := exists_uniform_normalizedConvolutionLaw_abs_exp hExp hmean
  refine ⟨(24/a^4)*B,by positivity,?_⟩
  intro n hn
  obtain ⟨hi,hb⟩ := h n hn
  have hI := hasAbsoluteExponentialMoment_integrable_pow ⟨a,ha,hi⟩ 4
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ x, (24/a^4)*Real.exp (a*|x|) ∂normalizedConvolutionLaw ν n := by
      apply integral_mono hI (hi.const_mul _)
      intro x
      have hp := Real.pow_div_factorial_le_exp (a*|x|) (mul_nonneg ha.le (abs_nonneg x)) 4
      norm_num [Nat.factorial_succ, mul_pow, abs_pow, abs_of_nonneg (show 0 ≤ x^4 by positivity)] at hp
      have ht := (div_le_iff₀ (by norm_num : (0:ℝ) < 24)).mp hp
      have ha4 : 0 < a^4 := by positivity
      change x^4 ≤ (24/a^4)*Real.exp (a*|x|)
      rw [div_mul_eq_mul_div,le_div_iff₀ ha4]
      have habs : |x|^4 = x^4 := by
        rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
      simpa only [mul_comm,habs] using ht
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (by positivity)

end KacLimitSet2611

