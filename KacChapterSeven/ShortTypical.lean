import KacChapterSeven.ShortWindow
import KacLimitSet2611.GaussianInnerWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem short_forward_inner :
    ∀ᵐ g ∂gaussianCoefficientMeasure, Tendsto (fun n : ℕ =>
      gaussianCenteredZeroCount (2*shortStart n) g / Real.log n) atTop (𝓝 0) := by
  filter_upwards [ae_gaussianCenteredZeroCount_strong_law] with g hg
  have hu := (tendsto_kacMainWindowStart_atTop (show (0:ℝ) < 0.95 by norm_num)).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  have ht := (tendsto_kacMainWindowStart_div_log (by norm_num : (0.95:ℝ)<1)).const_mul 2
  have hv := (hg.comp hu).mul ht
  rw [mul_zero,mul_zero] at hv
  apply hv.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n h
  change gaussianCenteredZeroCount (2*shortStart n) g / (2*shortStart n) *
    (2*(shortStart n/Real.log n)) = _
  change 0 < 2*shortStart n at h
  rw [← mul_div_assoc,←mul_div_assoc,div_mul_cancel₀ _ (ne_of_gt h)]

theorem short_reverse_inner :
    ∀ᵐ g ∂gaussianBilateralMeasure, Tendsto (fun n : ℕ =>
      gaussianCenteredZeroCount (2*shortStart n) (gaussianBackwardCoefficients n g) /
        Real.log n) atTop (𝓝 0) := by
  simpa only [gaussianCenteredZeroCount,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    shortStart,gaussianDegreeIntervalZeroCount] using
    ae_gaussianDegreeInner_count_div_log_tendsto_zero
      (tendsto_kacMainWindowStart_div_log (by norm_num : (0.95:ℝ) < 1))

def signedRootPrefix (n : ℕ) (g : Path) :=
  ∀ σ : ℝ, |σ| = 1 → RootPrefix n (signedKacCoefficients σ g)

theorem prefix_typical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Path) (hG : ∀ n, MeasurePreserving (G n) μ gaussianCoefficientMeasure) :
    Typical μ (fun n ω => signedRootPrefix n (G n ω)) := by
  have hh (σ : ℝ) (hσ : |σ| = 1) : Typical μ (fun n ω =>
      signedKacCoefficients σ (G n ω) ∉ gaussianSquareRootPrefixBad n) := by
    let H n := signedKacCoefficients σ ∘ G n
    have hH (n : ℕ) : MeasurePreserving (H n) μ gaussianCoefficientMeasure :=
      (signedKacCoefficients_measurePreserving hσ).comp (hG n)
    apply Typical.of_meas (fun n =>
      ((hH n).measurable (measurableSet_gaussianSquareRootPrefixBad _)).compl)
    apply ae_eventually_notMem_of_summable_measureReal
      (E := fun n => H n ⁻¹' gaussianSquareRootPrefixBad n)
    exact summable_gaussianSquareRootPrefixBad.congr (fun n =>
      ((hH n).measureReal_preimage (measurableSet_gaussianSquareRootPrefixBad
        n).nullMeasurableSet).symm)
  apply ((hh 1 (by norm_num)).combine (hh (-1) (by norm_num))).push
  refine Eventually.of_forall ?_
  intro n ω h σ hσ
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact rootPrefix_of_good h.1
  · exact rootPrefix_of_good h.2

end KacChapterSeven
