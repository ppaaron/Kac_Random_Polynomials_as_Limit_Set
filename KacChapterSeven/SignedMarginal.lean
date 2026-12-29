import KacChapterSeven.MarginalControl

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem signed_marginal_control (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∀ B : ℝ, MarginalBound ν B →
      ∃ Q, CoupledToGaussian ν Q ∧
        Q.real (signedMiss n (2*(B*logHorizon n ^ gapPower P)) (2*((logHorizon n ^ P)⁻¹))) ≤
          12*((n:ℝ)+2)^(-6:ℝ) := by
  filter_upwards [marginal_control P] with n hn
  intro ν _ B hν
  obtain ⟨R,hR,hc⟩ := hn _ B hν
  letI := hR.1
  let Ω := Path × Path
  let μ := R.prod R
  have hx : MeasurePreserving Prod.fst R (iidCoefficientMeasure ν) := ⟨measurable_fst,hR.2.1⟩
  have hg : MeasurePreserving Prod.snd R gaussianCoefficientMeasure := ⟨measurable_snd,hR.2.2⟩
  let X (p : Ω × Ω) := interleaveKacCoefficients p.1.1 p.2.1
  let G (p : Ω × Ω) := interleaveKacCoefficients p.1.2 p.2.2
  have hX : MeasurePreserving X μ (iidCoefficientMeasure ν) :=
    (measurePreserving_interleaveKacCoefficients ν).comp (hx.prod hx)
  have hG' := measurePreserving_interleaveKacCoefficients (gaussianReal 0 1)
  rw [iidCoefficientMeasure_gaussian] at hG'
  have hG : MeasurePreserving G μ gaussianCoefficientMeasure := hG'.comp (hg.prod hg)
  let J := fun p => (X p,G p)
  have hJ : Measurable J := hX.measurable.prodMk hG.measurable
  have hQ : CoupledToGaussian ν (μ.map J) := by
    refine ⟨Measure.isProbabilityMeasure_map hJ.aemeasurable,?_,?_⟩
    · rw [Measure.map_map measurable_fst hJ]; exact hX.map_eq
    · rw [Measure.map_map measurable_snd hJ]; exact hG.map_eq
  refine ⟨μ.map J,hQ,?_⟩
  let U := B*logHorizon n ^ gapPower P
  let E := (logHorizon n ^ P)⁻¹
  let F := controlFailure n U E
  have hm := (controlFailure_meas n U E).nullMeasurableSet (μ := R)
  have h₁ : MeasurePreserving Prod.fst μ R := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd μ R := measurePreserving_snd
  rw [Measure.real,Measure.map_apply hJ (signedMiss_meas _ _ _),show 12*((n:ℝ)+2)^(-6:ℝ) = 6*((n:ℝ)+2)^(-6:ℝ)+6*((n:ℝ)+2)^(-6:ℝ) by ring]
  have hs : J ⁻¹' signedMiss n (2*U) (2*E) ⊆ Prod.fst ⁻¹' F ∪ Prod.snd ⁻¹' F := by
    intro p hp
    by_contra h
    have hv := not_or.mp h
    exact hp (signed_interleave (show 0 ≤ E by unfold E; have := horizon_pos n; positivity)
      (not_not.mp hv.1) (not_not.mp hv.2))
  exact (measureReal_mono (μ := μ) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add ((h₁.measureReal_preimage hm).trans_le hc)
      ((h₂.measureReal_preimage hm).trans_le hc)))

end KacChapterSeven
