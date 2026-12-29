import KacLimitSet2611.GaussianCoefficientTail
import KacLimitSet2611.IidCoefficientSplit
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

def gaussianFuturePath (n : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ := g (k + (n + 1))

theorem gaussianFuturePath_preserving (n : ℕ) :
    MeasurePreserving (gaussianFuturePath n) gaussianCoefficientMeasure gaussianCoefficientMeasure := by
  exact measurePreserving_iidCoefficientReindex (gaussianReal 0 1) (fun k => k + (n + 1))
    (fun _ _ h => by dsimp only at h; omega)

theorem gaussian_future_envelope_tail {D : ℝ} (hD : 0 < D) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
      MeasurableSet {g : ℕ → ℝ | ∃ k : ℕ, C * T * ((k : ℝ) + 1) < |g (k + (n + 1))|} ∧
      gaussianCoefficientMeasure.real
        {g : ℕ → ℝ | ∃ k : ℕ, C * T * ((k : ℝ) + 1) < |g (k + (n + 1))|} ≤
          K * Real.exp (-(D * T)) := by
  obtain ⟨K, hK, hEnvelope⟩ := gaussianCoefficient_envelope_tail
  let C := max 1 D
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 D)
  refine ⟨C, K, hC, hK, ?_⟩
  intro n T hT
  have hMeas : MeasurableSet {g : ℕ → ℝ | ∃ k : ℕ, C * T * ((k : ℝ) + 1) < |g (k + (n + 1))|} := by
    simp only [setOf_exists]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_lt measurable_const (measurable_pi_apply (k + (n + 1))).abs
  refine ⟨hMeas, ?_⟩
  have hCT : 1 ≤ C * T := by
    exact (mul_le_mul_of_nonneg_right (le_max_left 1 D) (zero_le_one.trans hT)).trans' (by simpa using hT)
  have hRate : Real.exp (-(C * T)) ≤ Real.exp (-(D * T)) := by
    apply Real.exp_le_exp.mpr
    have hMul := mul_le_mul_of_nonneg_right (le_max_right 1 D) (zero_le_one.trans hT)
    exact neg_le_neg hMul
  have hBase : gaussianCoefficientMeasure.real
      {g : ℕ → ℝ | ∃ k : ℕ, (C * T) * ((k : ℝ) + 1) < |g k|} ≤ K * Real.exp (-(C * T)) := by
    have hh := ENNReal.toReal_mono (by finiteness) (hEnvelope (C * T) hCT)
    simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hK (Real.exp_pos _).le)] using hh
  exact (measureReal_preimage_le_of_preserving (gaussianFuturePath_preserving n)
    {g : ℕ → ℝ | ∃ k : ℕ, (C * T) * ((k : ℝ) + 1) < |g k|}).trans
      (hBase.trans (mul_le_mul_of_nonneg_left hRate hK))

end KacSecondMomentLimitSet
