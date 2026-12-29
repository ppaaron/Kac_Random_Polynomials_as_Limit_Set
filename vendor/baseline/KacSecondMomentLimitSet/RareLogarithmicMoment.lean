import KacSecondMomentLimitSet.IndependentBlockBudgets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem rare_logarithmic_exponential_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Ω → ℝ) (hW : Measurable W) (E : Set Ω) (hE : MeasurableSet E)
    (hExp : Integrable (fun sample => Real.exp (W sample)) P)
    {C M q : ℝ} (hM : 0 < M) (hMoment : (∫ sample, Real.exp (W sample) ∂P) ≤ C)
    (hProb : P.real E ≤ q) :
    Integrable (fun sample => Real.exp ((1 / 2 : ℝ) * E.indicator W sample)) P ∧
      mgf (E.indicator W) P (1 / 2) ≤ 1 + M * q + C / M := by
  classical
  let U (sample : Ω) := 1 + E.indicator (fun _ => M) sample + Real.exp (W sample) / M
  have hUI : Integrable U P := ((integrable_const 1).add ((integrable_const M).indicator hE)).add (hExp.div_const M)
  have hBound (sample : Ω) : ‖Real.exp ((1 / 2 : ℝ) * E.indicator W sample)‖ ≤ U sample := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases hIn : sample ∈ E
    · simp only [Set.indicator_of_mem hIn]
      have hSquare : Real.exp ((1 / 2 : ℝ) * W sample) ^ 2 = Real.exp (W sample) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hYoung : Real.exp ((1 / 2 : ℝ) * W sample) ≤ M + Real.exp (W sample) / M := by
        have hh : Real.exp ((1 / 2 : ℝ) * W sample) ≤ (M ^ 2 + Real.exp (W sample)) / M := by
          apply (le_div_iff₀ hM).mpr
          nlinarith only [sq_nonneg (Real.exp ((1 / 2 : ℝ) * W sample) - M), hSquare,
            mul_nonneg (Real.exp_pos ((1 / 2 : ℝ) * W sample)).le hM.le]
        exact hh.trans_eq (by field_simp <;> ring)
      dsimp only [U]
      rw [Set.indicator_of_mem hIn]
      linarith only [hYoung]
    · dsimp only [U]
      rw [Set.indicator_of_notMem hIn, Set.indicator_of_notMem hIn]
      simp only [mul_zero, Real.exp_zero, add_zero]
      exact le_add_of_nonneg_right (div_nonneg (Real.exp_pos _).le hM.le)
  have hTarget : Integrable (fun sample => Real.exp ((1 / 2 : ℝ) * E.indicator W sample)) P :=
    hUI.mono' ((hW.indicator hE).const_mul (1 / 2) |>.exp.aestronglyMeasurable) (ae_of_all _ hBound)
  refine ⟨hTarget, ?_⟩
  have hIntegral := integral_mono hTarget hUI (fun sample => by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hBound sample)
  have hIdentity : (∫ sample, U sample ∂P) = 1 + M * P.real E + (∫ sample, Real.exp (W sample) ∂P) / M := by
    change (∫ sample, ((fun _ : Ω => (1 : ℝ)) + E.indicator (fun _ => M)) sample + Real.exp (W sample) / M ∂P) = _
    rw [integral_add ((integrable_const 1).add ((integrable_const M).indicator hE)) (hExp.div_const M)]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const 1) ((integrable_const M).indicator hE),
      integral_div, integral_indicator_const M hE]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  change (∫ sample, Real.exp ((1 / 2 : ℝ) * E.indicator W sample) ∂P) ≤ _
  rw [hIdentity] at hIntegral
  have hOne := mul_le_mul_of_nonneg_left hProb hM.le
  have hTwo := div_le_div_of_nonneg_right hMoment hM.le
  linarith only [hIntegral, hOne, hTwo]

end KacSecondMomentLimitSet
