import KacFiniteMomentLimitSet.RevealedSparseData
import KacFiniteMomentLimitSet.ProductPathLaws

set_option autoImplicit false

/-! The joint original/filled coefficient pairs form an iid family.
Keeping only the two separate iid marginal laws would not establish the
independence required for the centered row residuals. -/

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

noncomputable def fillingPairMap (B : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (conditionalReconstruct (truncationSet B) z, z.2)

theorem fillingPairMap_measurable (B : ℝ) : Measurable (fillingPairMap B) :=
  (conditionalReconstruct_measurable (truncationSet_measurable B)).prodMk measurable_snd

noncomputable def filledPairLaw (ν : Measure ℝ) (B : ℝ) : Measure (ℝ × ℝ) :=
  (ν.prod (smallCoefficientLaw ν B)).map (fillingPairMap B)

theorem filledPairLaw_probability {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) : IsProbabilityMeasure (filledPairLaw ν B) := by
  letI := smallCoefficientLaw_probability hMass
  exact Measure.isProbabilityMeasure_map (fillingPairMap_measurable B).aemeasurable

theorem filledPairLaw_first {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) : (filledPairLaw ν B).map Prod.fst = ν := by
  rw [filledPairLaw, Measure.map_map measurable_fst (fillingPairMap_measurable B)]
  exact (conditionalReconstruct_preserves_law (truncationSet_measurable B) hMass).map_eq

theorem filledPairLaw_second {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) : (filledPairLaw ν B).map Prod.snd = smallCoefficientLaw ν B := by
  letI := smallCoefficientLaw_probability hMass
  rw [filledPairLaw, Measure.map_map measurable_snd (fillingPairMap_measurable B)]
  exact (show MeasurePreserving Prod.snd (ν.prod (smallCoefficientLaw ν B)) (smallCoefficientLaw ν B)
    from measurePreserving_snd).map_eq

theorem filled_pair_array_product_law {Ω ι : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hMass : ν (truncationSet B) ≠ 0)
    (raw X η : Ω → ι → ℝ)
    (hRaw : MeasurePreserving raw R (Measure.infinitePi (fun _ : ι => ν)))
    (hη : MeasurePreserving η R (Measure.infinitePi (fun _ : ι => smallCoefficientLaw ν B)))
    (hInd : IndepFun raw η R)
    (hIdentity : ∀ ω i, X ω i = conditionalReconstruct (truncationSet B) (raw ω i, η ω i)) :
    MeasurePreserving (fun ω => fun i => (X ω i, η ω i)) R (Measure.infinitePi (fun _ : ι => filledPairLaw ν B)) ∧
      iIndepFun (fun i => fun ω => (X ω i, η ω i)) R := by
  letI := smallCoefficientLaw_probability hMass
  letI := filledPairLaw_probability hMass
  have hJoint : MeasurePreserving (fun ω => (raw ω, η ω)) R
      ((Measure.infinitePi (fun _ : ι => ν)).prod (Measure.infinitePi (fun _ : ι => smallCoefficientLaw ν B))) := by
    refine ⟨hRaw.measurable.prodMk hη.measurable, ?_⟩
    have h := (indepFun_iff_map_prod_eq_prod_map_map hRaw.aemeasurable hη.aemeasurable).mp hInd
    rwa [hRaw.map_eq, hη.map_eq] at h
  have hPairs := (measurePreserving_pair_product_paths (ι := ι) ν (smallCoefficientLaw ν B)).comp hJoint
  have hFill : MeasurePreserving (fun z : ι → ℝ × ℝ => fun i => fillingPairMap B (z i))
      (Measure.infinitePi (fun _ : ι => ν.prod (smallCoefficientLaw ν B)))
      (Measure.infinitePi (fun _ : ι => filledPairLaw ν B)) := by
    refine ⟨measurable_pi_lambda _ (fun i => (fillingPairMap_measurable B).comp (measurable_pi_apply i)), ?_⟩
    exact Measure.infinitePi_map_pi _ (fun _ => fillingPairMap_measurable B)
  have hResult := hFill.comp hPairs
  have hEq : (fun ω => fun i => fillingPairMap B (raw ω i, η ω i)) = fun ω => fun i => (X ω i, η ω i) := by
    funext ω i
    rw [hIdentity]
    rfl
  change MeasurePreserving (fun ω => fun i => fillingPairMap B (raw ω i, η ω i)) R _ at hResult
  rw [hEq] at hResult
  exact ⟨hResult, product_path_coordinate_independent hResult⟩

end KacFiniteMomentLimitSet
