import KacSecondMomentLimitSet.GaussianFiniteFormSubgaussian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KacSecondMomentLimitSet

theorem subgaussian_half_scale_exponent {c M : ℝ} (hc : 0 < c) :
    -(M*Real.sqrt c/2)^2/(2*c) = -M^2/8 := by
  rw [div_pow,mul_pow,Real.sq_sqrt hc.le]
  field_simp [hc.ne']
  <;> ring

theorem subgaussian_half_scale_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) (hc : 0 < c) {M : ℝ} (hM : 0 ≤ M) :
    P.real {ω | M*Real.sqrt (c : ℝ)/2 ≤ |X ω|} ≤ 2*Real.exp (-M^2/8) := by
  have h := subgaussian_abs_tail hX (show 0 ≤ M*Real.sqrt (c : ℝ)/2 by positivity)
  rwa [subgaussian_half_scale_exponent (show (0 : ℝ) < c from hc)] at h

theorem exp_neg_two_le_quarter : Real.exp (-2 : ℝ) ≤ 1/4 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg,inv_eq_one_div]
  exact (div_le_div_iff₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)

theorem subgaussian_half_scale_good_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) (hXm : Measurable X) (hc : 0 < c) {M : ℝ} (hM : 4 ≤ M) :
    (1/2 : ℝ) ≤ P.real {ω | |X ω| < M*Real.sqrt (c : ℝ)/2} := by
  let B : Set Ω := {ω | M*Real.sqrt (c : ℝ)/2 ≤ |X ω|}
  have hB : MeasurableSet B := measurableSet_le measurable_const hXm.abs
  have hTail : P.real B ≤ 1/2 := by
    have h := subgaussian_half_scale_tail hX hc (by linarith : 0 ≤ M)
    have hSquare : 16 ≤ M^2 := by nlinarith
    have hExp : Real.exp (-M^2/8) ≤ 1/4 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_two_le_quarter
    exact h.trans (by nlinarith)
  have hEq : {ω | |X ω| < M*Real.sqrt (c : ℝ)/2} = Bᶜ := by
    ext ω
    simp only [B,Set.mem_setOf_eq,Set.mem_compl_iff,not_le]
  rw [hEq,measureReal_compl hB,probReal_univ]
  linarith

end KacSecondMomentLimitSet
