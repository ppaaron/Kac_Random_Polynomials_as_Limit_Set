import KacFiniteMomentLimitSet.BoundedNormalizedSums
import KacLimitSet2611.CoupledDifferenceExponentialMoment
import KacLimitSet2611.FiniteBlockErrorMoments

set_option autoImplicit false

/-! A fixed exponential-moment bound for a normalized block coupling
error, uniformly over the changing bounded coefficient law and the coupling. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem standardGaussian_fixed_absolute_exponential :
    Integrable (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * |x|)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp ((1 / 2 : ℝ) * |x|) ∂gaussianReal 0 1) ≤ 2 * Real.exp 1 := by
  apply absolute_exponential_of_two_mgf_bounds measurable_id (by norm_num)
  · refine ⟨integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (1 / 2), ?_⟩
    rw [mgf_id_gaussianReal]
    apply Real.exp_le_exp.mpr
    norm_num
  · refine ⟨integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(1 / 2)), ?_⟩
    rw [mgf_id_gaussianReal]
    apply Real.exp_le_exp.mpr
    norm_num

noncomputable def universalCouplingExponentialConstant : ℝ := Real.exp (Real.exp 1) + Real.exp 1

theorem universalCouplingExponentialConstant_pos : 0 < universalCouplingExponentialConstant := by
  unfold universalCouplingExponentialConstant
  positivity

theorem bounded_coupled_normalized_error_exponential
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} (hd : 0 < d) {B : ℝ}
    (hBound : ∀ᵐ x ∂ν, |x| ≤ B) (hMean : (∫ x : ℝ, x ∂ν) = 0)
    (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) (hB : B ≤ Real.sqrt (d : ℝ))
    (P : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure P]
    (hFirst : P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν))
    (hSecondLaw : P.map Prod.snd = standardGaussianFinProduct d) :
    let U (z : (Fin d → ℝ) × (Fin d → ℝ)) := normalizedFiniteBlockSum z.1 - normalizedFiniteBlockSum z.2
    Integrable (fun z => Real.exp ((1 / 4 : ℝ) * |U z|)) P ∧
      (∫ z, Real.exp ((1 / 4 : ℝ) * |U z|) ∂P) ≤ universalCouplingExponentialConstant ∧
      (∫ z, U z ∂P) = 0 := by
  dsimp only
  let X (z : (Fin d → ℝ) × (Fin d → ℝ)) := normalizedFiniteBlockSum z.1
  let Y (z : (Fin d → ℝ) × (Fin d → ℝ)) := normalizedFiniteBlockSum z.2
  have hXm : Measurable X := (measurable_normalizedFiniteBlockSum d).comp measurable_fst
  have hYm : Measurable Y := (measurable_normalizedFiniteBlockSum d).comp measurable_snd
  have hN := bounded_normalized_sum_absolute_exponential hd hBound hMean hSecond hB
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hNX : Integrable (fun z => Real.exp ((1 / 2 : ℝ) * |X z|)) P ∧
      (∫ z, Real.exp ((1 / 2 : ℝ) * |X z|) ∂P) ≤ 2 * Real.exp (Real.exp 1) := by
    have hI : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * |normalizedFiniteBlockSum x|)) (P.map Prod.fst) := by
      rw [hFirst]
      exact hN.1
    refine ⟨hI.comp_measurable measurable_fst, ?_⟩
    have hMap := integral_map (μ := P) measurable_fst.aemeasurable hI.aestronglyMeasurable
    rw [hFirst] at hMap
    change _ = ∫ z, Real.exp ((1 / 2 : ℝ) * |X z|) ∂P at hMap
    rw [← hMap]
    exact hN.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos 1])) (by norm_num))
  have hYLaw : P.map Y = gaussianReal 0 1 := by
    change P.map (normalizedFiniteBlockSum ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_normalizedFiniteBlockSum d) measurable_snd, hSecondLaw]
    exact (map_normalizedFiniteBlockSum (gaussianReal 0 1) d).trans (normalizedConvolutionLaw_standardGaussian hd)
  have hNY : Integrable (fun z => Real.exp ((1 / 2 : ℝ) * |Y z|)) P ∧
      (∫ z, Real.exp ((1 / 2 : ℝ) * |Y z|) ∂P) ≤ 2 * Real.exp 1 := by
    have hI : Integrable (fun y : ℝ => Real.exp ((1 / 2 : ℝ) * |y|)) (P.map Y) := by
      rw [hYLaw]
      exact standardGaussian_fixed_absolute_exponential.1
    refine ⟨hI.comp_measurable hYm, ?_⟩
    have hMap := integral_map (μ := P) hYm.aemeasurable hI.aestronglyMeasurable
    rw [hYLaw] at hMap
    exact hMap.symm.trans_le standardGaussian_fixed_absolute_exponential.2
  have hErr := integral_exp_abs_sub_le_of_marginal_moments hXm hYm
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by convert hNX.1 using 1 <;> norm_num)
    (by convert hNY.1 using 1 <;> norm_num)
  have hMom := finiteBlockTotalError_moments hd hMean hSecond hFirst hSecondLaw
  refine ⟨hErr.1, hErr.2.trans ?_, ?_⟩
  · unfold universalCouplingExponentialConstant
    linarith only [hNX.2, hNY.2]
  · have hEq (z : (Fin d → ℝ) × (Fin d → ℝ)) :
        X z - Y z = finiteBlockTotalError z / Real.sqrt (d : ℝ) := by
      unfold X Y normalizedFiniteBlockSum finiteBlockTotalError
      rw [Finset.sum_sub_distrib]
      ring
    change (∫ z, X z - Y z ∂P) = 0
    simp_rw [hEq]
    rw [integral_div, hMom.2.1, zero_div]

end KacFiniteMomentLimitSet
