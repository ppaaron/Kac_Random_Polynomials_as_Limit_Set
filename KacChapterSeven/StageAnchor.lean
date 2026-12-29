import KacChapterSeven.StageFamily

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from UniformCappedSmallSupport.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Set KacLimitSet2611
open scoped ENNReal
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_anchor_and_small_support
    {A : ℝ} (hA : 0 < A) :
    ∃ L r η : ℝ, 1 ≤ L ∧ 0 < r ∧ 0 < η ∧ η < 1 ∧
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost A ν → ∀ B ≥ L, 1 / 2 ≤ ν.real (truncationSet B) ∧
        IsProbabilityMeasure (smallCoefficientLaw ν B) ∧
        η ≤ (smallCoefficientLaw ν B).real {x : ℝ | r ≤ |x|}) ∧
      ∀ q > 0, ∃ b > 0, b ≤ r ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost A ν → ∀ B ≥ L,
        (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0 ∧ |x| < b} ≤
          q * (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0} := by
  let L : ℝ := 2
  let r := intervalRadius A
  let η : ℝ := 1/4
  have hr : 0 < r := by unfold r intervalRadius; positivity
  have hη : 0 < η := by norm_num [η]
  have hAt (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : StageAtMost A ν) (B : ℝ) (hB : L ≤ B) : 1 / 2 ≤ ν.real (truncationSet B) ∧
      IsProbabilityMeasure (smallCoefficientLaw ν B) ∧ η ≤ (smallCoefficientLaw ν B).real {x : ℝ | r ≤ |x|} := by
    have hData (B : ℝ) (hB : L ≤ B) := stage_capped_gap hν hB
    have hMass := (hData B hB).1
    have hMassPos : 0 < ν.real (truncationSet B) := by linarith only [hMass]
    have hProb := smallCoefficientLaw_probability (ν := ν)
      (B := B) (by intro h; rw [measureReal_def, h, ENNReal.toReal_zero] at hMassPos; linarith only [hMassPos])
    letI := hProb
    refine ⟨hMass, hProb, ?_⟩
    have hGap := (hData B hB).2 0
    simp only [zero_sub, zero_add] at hGap
    have hSum := probReal_add_probReal_compl (μ := smallCoefficientLaw ν B) (s := Icc (-r) r) measurableSet_Icc
    have hSub : (Icc (-r) r)ᶜ ⊆ {x : ℝ | r ≤ |x|} := by
      intro x hx
      by_contra h
      have hAbs : |x| ≤ r := (lt_of_not_ge h).le
      exact hx (abs_le.mp hAbs)
    have hMono := measureReal_mono (μ := smallCoefficientLaw ν B) hSub
    unfold η r
    linarith only [hGap, hSum, hMono]
  refine ⟨L, r, η, by norm_num [L], hr, hη, by norm_num [η], hAt, ?_⟩
  intro q hq
  obtain ⟨b₀,hb₀,hsmall⟩ := stage_near_zero hA (show 0 < q * η / 2 by positivity)
  refine ⟨min b₀ r, lt_min hb₀ hr, min_le_right _ _, ?_⟩
  intro ν _ hν B hB
  have hSmall := hsmall ν hν
  letI : IsProbabilityMeasure (smallCoefficientLaw ν B) := (hAt ν hν B hB).2.1
  have hNonzero : η ≤ (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0} :=
    (hAt ν hν B hB).2.2.trans (measureReal_mono (fun x hx =>
      abs_pos.mp (hr.trans_le hx)))
  apply capped_small_nonzero_relative (hAt ν hν B hB).1 hq.le hη.le hNonzero
  exact (measureReal_mono (μ := ν) (show {x : ℝ | x ≠ 0 ∧ |x| < min b₀ r} ⊆
    {x : ℝ | x ≠ 0 ∧ |x| < b₀} from fun x hx =>
      ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)).trans hSmall

end KacChapterSeven
