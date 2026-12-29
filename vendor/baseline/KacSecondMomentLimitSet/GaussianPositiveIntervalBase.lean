import KacSecondMomentLimitSet.GaussianPathNegation
import KacLimitSet2611.GaussianFirstMoment
import KacLimitSet2611.GaussianCountMomentBounds

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_positive_interval_probability_lower {L : ℝ} (hL : 0 < L) :
    (1-L/Real.pi)/2 ≤ gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 L) := by
  let E : Set (ℕ → ℝ) := {g | gaussianIntervalZeroCount 0 L g = 0}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_gaussianIntervalZeroCount 0 L) measurable_const
  have hInt : Integrable (gaussianZeroCount L) gaussianCoefficientMeasure := by
    simpa only [pow_one] using integrable_gaussianZeroCount_nat_pow L 1
  have hTail : gaussianCoefficientMeasure.real Eᶜ ≤ L/Real.pi := by
    calc
      _ = ∫ g, Eᶜ.indicator (fun _ => (1 : ℝ)) g ∂gaussianCoefficientMeasure :=
        (integral_indicator_one hE.compl).symm
      _ ≤ ∫ g, gaussianZeroCount L g ∂gaussianCoefficientMeasure := by
        apply integral_mono ((integrable_const 1).indicator hE.compl) hInt
        intro g
        by_cases hg : g ∈ Eᶜ
        · rw [Set.indicator_of_mem hg]
          have hNz : gaussianIntervalZeroCount 0 L g ≠ 0 := hg
          change (1 : ℝ) ≤ (gaussianIntervalZeroCount 0 L g : ℝ)
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNz
        · rw [Set.indicator_of_notMem hg]
          exact gaussianZeroCount_nonneg L g
      _ = L/Real.pi := integral_gaussianZeroCount_eq_length_div_pi hL
  have hComplement : gaussianCoefficientMeasure.real E + gaussianCoefficientMeasure.real Eᶜ = 1 := by
    simpa only [probReal_univ] using (measureReal_add_measureReal_compl (μ := gaussianCoefficientMeasure) hE)
  have hUnion : (gaussianPositiveInterval 0 L ∪ gaussianNegativeInterval 0 L : Set (ℕ → ℝ)) =ᵐ[gaussianCoefficientMeasure] E := by
    filter_upwards [gaussianRegularProcess_ne_zero_ae 0] with g hg
    apply propext
    change ((gaussianIntervalZeroCount 0 L g = 0 ∧ 0 < gaussianRegularProcess 0 g) ∨
      (gaussianIntervalZeroCount 0 L g = 0 ∧ gaussianRegularProcess 0 g < 0)) ↔ gaussianIntervalZeroCount 0 L g = 0
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      rcases lt_or_gt_of_ne hg with hNeg | hPos
      · exact Or.inr ⟨h,hNeg⟩
      · exact Or.inl ⟨h,hPos⟩
  have hBound : gaussianCoefficientMeasure.real E ≤
      gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 L) +
        gaussianCoefficientMeasure.real (gaussianNegativeInterval 0 L) := by
    rw [← measureReal_congr hUnion]
    exact measureReal_union_le _ _
  rw [← gaussian_positive_negative_interval_probability hL] at hBound
  linarith

theorem gaussian_positive_interval_two_probability_lower :
    (1 : ℝ)/6 ≤ gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 2) := by
  have hBase := gaussian_positive_interval_probability_lower (by norm_num : (0 : ℝ) < 2)
  have hPi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hDiv : (2 : ℝ)/Real.pi ≤ 2/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPi
  linarith

end KacSecondMomentLimitSet
