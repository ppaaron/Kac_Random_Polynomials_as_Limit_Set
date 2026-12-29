import KacLimitSet2611.BoundedConvolutionReplacement
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Scalar laws of finite independent sums and their Gaussian targets. -/
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal

namespace KacLimitSet2611

theorem map_sum_range_eq_realConvolutionPower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ) (hm : ∀ i,Measurable (X i)) (hi : iIndepFun X μ)
    (hν : ∀ i,μ.map (X i)=ν) (n : ℕ) :
    μ.map (fun ω => ∑ i∈Finset.range n,X i ω)=realConvolutionPower ν n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,realConvolutionPower,Measure.map_const,
      measure_univ,one_smul]
  | succ n ih =>
    let S (ω : Ω) := ∑ i∈Finset.range n,X i ω
    have hS : Measurable S := Finset.measurable_sum _ (fun i _ => hm i)
    have hU : n∉Finset.range n := by simp
    have hI : IndepFun S (X n) μ := by
      have he : S=(∑ i∈Finset.range n,X i) := by funext ω; simp only [S,Finset.sum_apply]
      rw [he]
      exact hi.indepFun_finset_sum_of_notMem hm hU
    have hEq : (fun ω => ∑ i∈Finset.range (n+1),X i ω)=S+X n := by
      funext ω
      simp only [Finset.sum_range_succ,Pi.add_apply,S]
    rw [hEq,hI.map_add_eq_map_conv_map₀ hS.aemeasurable (hm n).aemeasurable,hν,realConvolutionPower]
    congr 1

theorem realConvolutionPower_standardGaussian (n : ℕ) :
    realConvolutionPower (gaussianReal 0 1) n=gaussianReal 0 (n:ℝ≥0) := by
  induction n with
  | zero => simp only [realConvolutionPower,Nat.cast_zero,gaussianReal_zero_var]
  | succ n ih =>
    rw [realConvolutionPower,ih,gaussianReal_conv_gaussianReal,zero_add,Nat.cast_succ]

noncomputable def normalizedConvolutionLaw (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (realConvolutionPower ν n).map (fun x => x/Real.sqrt (n:ℝ))

instance normalizedConvolutionLaw_isProbabilityMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) : IsProbabilityMeasure (normalizedConvolutionLaw ν n) :=
  Measure.isProbabilityMeasure_map (measurable_id.div_const _).aemeasurable

theorem normalizedConvolutionLaw_standardGaussian {n : ℕ} (hn : 0 < n) :
    normalizedConvolutionLaw (gaussianReal 0 1) n=gaussianReal 0 1 := by
  unfold normalizedConvolutionLaw
  rw [realConvolutionPower_standardGaussian,gaussianReal_map_div_const,zero_div]
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
  congr 1
  apply Subtype.ext
  change (n:ℝ)/(Real.sqrt (n:ℝ))^2=1
  rw [Real.sq_sqrt hN.le,div_self hN.ne']

end KacLimitSet2611

