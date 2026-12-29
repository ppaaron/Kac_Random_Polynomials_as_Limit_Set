import KacFiniteMomentLimitSet.KacSparseRowBridge
import KacFiniteMomentLimitSet.SignedRowProbability
import KacLimitSet2611.TwoSignedWindowCounts

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem gaussianSignedBackwardCoefficients_real_process_ae :
    ∀ᵐ G ∂gaussianBilateralMeasure, ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 → ∀ u : ℝ,
      gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ G) =
        gaussianDegreeProcess n (σ * u) G := by
  have hEach (n : ℕ) (s : Bool) : ∀ᵐ G ∂gaussianBilateralMeasure, ∀ u : ℝ,
      gaussianComplexSechSeries (gaussianSignedBackwardCoefficients n (rowSign s) G) (u : ℂ) =
        (gaussianRegularProcess u (gaussianSignedBackwardCoefficients n (rowSign s) G) : ℂ) :=
    (gaussianSignedBackwardCoefficients_preserving n (rowSign_abs s)).quasiMeasurePreserving.ae
      gaussianComplexSechSeries_real_agreement_ae
  filter_upwards [complexGaussianDegreeRaw_real_agreement_ae,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hEach n))] with G hG hReal
  intro n σ hσ u
  obtain ⟨s, rfl⟩ := exists_rowSign hσ
  apply Complex.ofReal_injective
  rw [← hReal n s u, gaussianSignedBackwardCoefficients_complex_series, hG n _ (rowSign_abs s) u]

theorem gaussianSignedBackwardCoefficients_counts_ae :
    ∀ᵐ G ∂gaussianBilateralMeasure, ∀ n : ℕ, ∀ a b : ℝ, 0 < a →
      gaussianIntervalZeroCount a b (gaussianSignedBackwardCoefficients n 1 G) +
        gaussianIntervalZeroCount a b (gaussianSignedBackwardCoefficients n (-1) G) =
          gaussianDegreeExteriorZeroCount n a b G := by
  filter_upwards [gaussianSignedBackwardCoefficients_real_process_ae] with G hG
  intro n a b ha
  have hPos (t : ℝ) := hG n 1 (by norm_num) t
  have hNeg (t : ℝ) := hG n (-1) (by norm_num) t
  simp only [one_mul] at hPos
  simp only [neg_one_mul] at hNeg
  have hFinPos : {t | t ∈ Icc a b ∧ gaussianDegreeProcess n t G = 0}.Finite := by
    simpa only [← hPos] using gaussianIntervalZeroCount_finite a b (gaussianSignedBackwardCoefficients n 1 G)
  have hFinNeg : {t | t ∈ Icc a b ∧ gaussianDegreeProcess n (-t) G = 0}.Finite := by
    simpa only [← hNeg] using gaussianIntervalZeroCount_finite a b (gaussianSignedBackwardCoefficients n (-1) G)
  unfold gaussianIntervalZeroCount gaussianDegreeExteriorZeroCount
  simp only [hPos, hNeg]
  exact (ncard_zeroSet_two_signed_intervals ha hFinPos hFinNeg).symm

theorem gaussianSignedBackwardCoefficients_counts_le_full_ae :
    ∀ᵐ G ∂gaussianBilateralMeasure, ∀ n : ℕ, ∀ a b R : ℝ, 0 < a → a ≤ b → b ≤ R →
      gaussianIntervalZeroCount a b (gaussianSignedBackwardCoefficients n 1 G) +
        gaussianIntervalZeroCount a b (gaussianSignedBackwardCoefficients n (-1) G) ≤
          gaussianDegreeIntervalZeroCount n (-R) R G := by
  filter_upwards [gaussianSignedBackwardCoefficients_counts_ae] with G hG
  intro n a b R ha hab hbR
  rw [hG n a b ha]
  apply Set.ncard_le_ncard _ (gaussianIntervalZeroCount_finite (-R) R (gaussianBackwardCoefficients n G))
  intro t ht
  rcases ht.1 with hn | hp
  · exact ⟨⟨by linarith only [hn.1, hbR], by linarith only [hn.2, ha, hab, hbR]⟩, ht.2⟩
  · exact ⟨⟨by linarith only [hp.1, ha, hab, hbR], hp.2.trans hbR⟩, ht.2⟩

end KacFiniteMomentLimitSet
