import KacChapterSeven.BackgroundSample

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

theorem select_background {q c ε δ : ℝ} (hc : d < c) (hr : fraction*kacRate c < 1)
    (hq : 1/2 ≤ q) (hq' : q < fraction) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∀ ν : Measure ℝ, ∀ [IsProbabilityMeasure ν],
      BoundedUnit (logHorizon (padIndex K)) ν →
      ∃ μ : Measure BackSample, IsProbabilityMeasure μ ∧
        MeasurePreserving backPath μ (iidCoefficientMeasure ν) ∧
        ∃ F : Set BackSample, MeasurableSet F ∧ μ.real F ≤ δ ∧
        ∀ p ∉ F, backgroundClose K (backPath p) (backGaussian p) ∧
          ∃ n, selectedDegree q c ε K n (backGaussian p) := by
  filter_upwards [padIndex_growth.eventually (signed_triangular_control 1),padded_control,
    (pathLoss_limit.comp padIndex_growth).eventually (ge_mem_nhds (by positivity : 0 < δ/4)),
    selected_degree_exists hc hr hq hq' he (half_pos hd)] with K ht hv hl hs ν _ hν
  obtain ⟨Q,hQ,hmiss⟩ := ht ν hν
  letI := hQ.1
  let μ := Q.prod gaussianCoefficientMeasure
  obtain ⟨hx,hg⟩ := backSample_laws hQ
  obtain ⟨F,hF,hf,hsel⟩ := hs
  let A := signedMiss (padIndex K) (2*logHorizon (padIndex K) ^ basePower 1)
    (2*((logHorizon (padIndex K)^1)⁻¹))
  have ha : MeasurableSet A := signedMiss_meas _ _ _
  have hfst : MeasurePreserving Prod.fst μ Q := measurePreserving_fst
  refine ⟨μ,inferInstance,hx,Prod.fst ⁻¹' A ∪ backGaussian ⁻¹' F,
    (measurable_fst ha).union (hg.measurable hF),?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    rw [hfst.measureReal_preimage ha.nullMeasurableSet,hg.measureReal_preimage hF.nullMeasurableSet]
    apply (add_le_add hmiss hf).trans
    change pathLoss (padIndex K) ≤ δ/4 at hl
    linarith only [hl]
  · exact fun p hp => ⟨hv p (fun hh => hp (Or.inl hh)),
      hsel _ (fun hh => hp (Or.inr hh))⟩

end KacChapterSeven
