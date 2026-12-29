import KacSecondMomentLimitSet.GaussianPositiveInterval

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem gaussianPositiveInterval_inter_subset {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    gaussianPositiveInterval a b ∩ gaussianPositiveInterval b c ⊆ gaussianPositiveInterval a c := by
  intro g hg
  have hAB : gaussianIntervalZeroCount a b g = 0 := hg.1.1
  have hBC : gaussianIntervalZeroCount b c g = 0 := hg.2.1
  have hPos : 0 < gaussianRegularProcess b g := hg.2.2
  refine ⟨?_, hg.1.2⟩
  rw [gaussianIntervalZeroCount_add hab hbc g (ne_of_gt hPos), hAB, hBC, Nat.add_zero]

theorem gaussianPositiveInterval_subset {a b c : ℝ} (hbc : b ≤ c) :
    gaussianPositiveInterval a c ⊆ gaussianPositiveInterval a b := by
  intro g hg
  refine ⟨?_, hg.2⟩
  exact Nat.eq_zero_of_le_zero ((gaussianIntervalZeroCount_mono le_rfl hbc g).trans_eq hg.1)

theorem gaussian_positive_interval_probability_product {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    gaussianCoefficientMeasure.real (gaussianPositiveInterval a b) *
      gaussianCoefficientMeasure.real (gaussianPositiveInterval b c) ≤
        gaussianCoefficientMeasure.real (gaussianPositiveInterval a c) :=
  (gaussian_positive_intervals_association hab hbc).trans
    (measureReal_mono (gaussianPositiveInterval_inter_subset hab.le hbc.le))

end KacSecondMomentLimitSet
