import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance unitIntervalMeasure_isProbability : IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure]

theorem unitIntervalMeasure_ae_mem : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

theorem continuous_integrable_unitInterval {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f unitIntervalMeasure := hf.integrableOn_Icc

theorem unitInterval_integral_translate (f : ℝ → ℝ) (a : ℝ) :
    (∫ t, f (a + t) ∂unitIntervalMeasure) = ∫ t in a..a + 1, f t := by
  rw [unitIntervalMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_left]
  simp only [add_zero, add_comm 1 a]

end KacSecondMomentLimitSet
