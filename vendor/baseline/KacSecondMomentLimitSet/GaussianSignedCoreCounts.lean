import KacLimitSet2611.GaussianForwardSignedLaw
import KacLimitSet2611.TwoSignedWindowCounts
import KacFiniteMomentLimitSet.GaussianDegreeUniformTail

set_option autoImplicit false

open MeasureTheory Set Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_signed_window_counts_le_full_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ a b R : ℝ, 0 < a → a ≤ b → b ≤ R →
      gaussianIntervalZeroCount a b (signedKacCoefficients 1 sample) +
        gaussianIntervalZeroCount a b (signedKacCoefficients (-1) sample) ≤
          gaussianIntervalZeroCount (-R) R sample := by
  filter_upwards [ae_gaussianRegularProcess_signed (σ := 1) (by norm_num),
    ae_gaussianRegularProcess_signed (σ := -1) (by norm_num)] with sample hPos hNeg
  simp only [one_mul] at hPos
  simp only [neg_one_mul] at hNeg
  intro a b R ha hab hbR
  have hFinPos : {u | u ∈ Icc a b ∧ gaussianRegularProcess u sample = 0}.Finite :=
    gaussianIntervalZeroCount_finite a b sample
  have hFinNeg : {u | u ∈ Icc a b ∧ gaussianRegularProcess (-u) sample = 0}.Finite := by
    simpa only [← hNeg] using gaussianIntervalZeroCount_finite a b (signedKacCoefficients (-1) sample)
  have hEq := ncard_zeroSet_two_signed_intervals ha hFinPos hFinNeg
  unfold gaussianIntervalZeroCount
  simp only [hPos, hNeg]
  rw [← hEq]
  apply Set.ncard_le_ncard _ (gaussianIntervalZeroCount_finite (-R) R sample)
  intro u hu
  rcases hu.1 with hLeft | hRight
  · exact ⟨⟨by linarith only [hLeft.1, hbR], by linarith only [hLeft.2, ha, hab, hbR]⟩, hu.2⟩
  · exact ⟨⟨by linarith only [hRight.1, ha, hab, hbR], hRight.2.trans hbR⟩, hu.2⟩

theorem gaussian_coefficient_full_interval_exponential_tail {c : ℝ} (hc : kacCriticalLevel < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop,
      gaussianCoefficientMeasure.real {g | c * T ≤ (gaussianIntervalZeroCount (-T / 2) (T / 2) g : ℝ)} ≤
        Real.exp (-(1 + δ) * T) := by
  obtain ⟨δ, hδ, hTail⟩ := gaussian_degree_full_interval_exponential_tail hc
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hTail] with T hT
  have hMP : MeasurePreserving (gaussianBackwardCoefficients 0) gaussianBilateralMeasure gaussianCoefficientMeasure :=
    ⟨measurable_gaussianBackwardCoefficients 0, gaussianBackwardCoefficients_map 0⟩
  have hE : MeasurableSet {g : ℕ → ℝ | c * T ≤ (gaussianIntervalZeroCount (-T / 2) (T / 2) g : ℝ)} :=
    measurableSet_le measurable_const ((Measurable.of_discrete : Measurable (fun j : ℕ => (j : ℝ))).comp
      (measurable_gaussianIntervalZeroCount _ _))
  rw [← hMP.measureReal_preimage hE.nullMeasurableSet]
  exact hT 0

end KacSecondMomentLimitSet
