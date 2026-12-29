import KacFiniteMomentLimitSet.HeterogeneousConditionalFilling
import KacFiniteMomentLimitSet.OutlierRows
import KacFiniteMomentLimitSet.RevealedSparseData

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def cappedRowMeasure (ν : Measure ℝ) (τ : ℕ → ℝ) : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (iidCoefficientMeasure ν).prod (Measure.infinitePi (fun i => smallCoefficientLaw ν (τ i)))

noncomputable def cappedFilledRow (τ : ℕ → ℝ) (z : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ → ℝ :=
  reconstructHeterogeneousArray (fun i => truncationSet (τ i)) z

theorem cappedRowMeasure_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {τ : ℕ → ℝ} (hMass : ∀ i, ν (truncationSet (τ i)) ≠ 0) : IsProbabilityMeasure (cappedRowMeasure ν τ) := by
  letI : ∀ i, IsProbabilityMeasure (smallCoefficientLaw ν (τ i)) := fun i => smallCoefficientLaw_probability (hMass i)
  unfold cappedRowMeasure
  infer_instance

theorem cappedFilledRow_preserving {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {τ : ℕ → ℝ} (hMass : ∀ i, ν (truncationSet (τ i)) ≠ 0) :
    MeasurePreserving (cappedFilledRow τ) (cappedRowMeasure ν τ) (iidCoefficientMeasure ν) :=
  reconstructHeterogeneousArray_preserves_law (fun _ : ℕ => ν) (fun i => truncationSet_measurable (τ i)) hMass

theorem capped_row_revealed_independent_of_free_array
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {τ : ℕ → ℝ}
    (hMass : ∀ i, ν (truncationSet (τ i)) ≠ 0) :
    (∀ᵐ z ∂cappedRowMeasure ν τ,
      (fun i => revealedCoefficient (τ i) (cappedFilledRow τ z i)) = fun i => revealedCoefficient (τ i) (z.1 i)) ∧
      IndepFun (fun z => fun i => revealedCoefficient (τ i) (cappedFilledRow τ z i)) Prod.snd (cappedRowMeasure ν τ) :=
  heterogeneous_revealed_data_preserved (fun _ : ℕ => ν) (fun i => truncationSet_measurable (τ i)) hMass
    (fun i => revealedCoefficient (τ i)) (fun i => revealedCoefficient_measurable (τ i)) (fun _ => 0)
    (fun _ _ hx => revealedCoefficient_zero_on_small hx)

theorem capped_row_flags_and_cost_preserved
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {τ : ℕ → ℝ}
    (hMass : ∀ i, ν (truncationSet (τ i)) ≠ 0) :
    ∀ᵐ z ∂cappedRowMeasure ν τ, ∀ i : ℕ,
      (τ i < |cappedFilledRow τ z i| ↔ τ i < |z.1 i|) ∧
      (τ i < |z.1 i| → cappedFilledRow τ z i = z.1 i) ∧
      ∀ c : ℝ, outlierCost c (τ i) (cappedFilledRow τ z i) = outlierCost c (τ i) (z.1 i) := by
  letI : ∀ i, IsProbabilityMeasure (smallCoefficientLaw ν (τ i)) := fun i => smallCoefficientLaw_probability (hMass i)
  have hSmall : ∀ᵐ z ∂cappedRowMeasure ν τ, ∀ i, |z.2 i| ≤ τ i := by
    apply ae_all_iff.mpr
    intro i
    have hEval : MeasurePreserving (fun z : (ℕ → ℝ) × (ℕ → ℝ) => z.2 i)
        (cappedRowMeasure ν τ) (smallCoefficientLaw ν (τ i)) :=
      (measurePreserving_eval_infinitePi (fun i => smallCoefficientLaw ν (τ i)) i).comp measurePreserving_snd
    exact hEval.quasiMeasurePreserving.ae (smallCoefficientLaw_ae_bounded ν (τ i))
  filter_upwards [hSmall] with z hz
  intro i
  by_cases hi : |z.1 i| ≤ τ i
  · have hX : cappedFilledRow τ z i = z.2 i := by
      simp [cappedFilledRow, reconstructHeterogeneousArray, conditionalReconstruct, truncationSet, hi]
    rw [hX]
    refine ⟨iff_of_false (not_lt.mpr (hz i)) (not_lt.mpr hi), fun h => False.elim ((not_lt.mpr hi) h), ?_⟩
    intro c
    simp only [outlierCost, if_neg (not_lt.mpr (hz i)), if_neg (not_lt.mpr hi)]
  · have hX : cappedFilledRow τ z i = z.1 i := by
      simp [cappedFilledRow, reconstructHeterogeneousArray, conditionalReconstruct, truncationSet, hi]
    rw [hX]
    exact ⟨Iff.rfl, fun _ => rfl, fun _ => rfl⟩

end KacFiniteMomentLimitSet
