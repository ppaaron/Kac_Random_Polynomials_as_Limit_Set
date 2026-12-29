import KacFiniteMomentLimitSet.ConditionalFilling
import KacFiniteMomentLimitSet.PairedProductLaw

set_option autoImplicit false

/-! Whole-array independent filling. Any coupling attached to the filled
array remains independent of all revealed data after reconstruction.
This statement does not supply a quantitative strong approximation. -/

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

noncomputable def reconstructArray {ι : Type*} (S : Set ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i => conditionalReconstruct S (z.1 i, z.2 i)

theorem reconstructArray_measurable {ι : Type*} {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (@reconstructArray ι S) :=
  measurable_pi_lambda _ (fun i => (conditionalReconstruct_measurable hS).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem reconstructArray_preserves_law {ι : Type*}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Set ℝ}
    (hS : MeasurableSet S) (hMass : ν S ≠ 0) :
    MeasurePreserving (@reconstructArray ι S)
      ((Measure.infinitePi (fun _ : ι => ν)).prod
        (Measure.infinitePi (fun _ : ι => ProbabilityTheory.cond ν S)))
      (Measure.infinitePi (fun _ : ι => ν)) := by
  let η := ProbabilityTheory.cond ν S
  letI : IsProbabilityMeasure η := cond_isProbabilityMeasure hMass
  have hCoord := conditionalReconstruct_preserves_law hS hMass
  have hMap : MeasurePreserving
      (fun z : ι → ℝ × ℝ => fun i => conditionalReconstruct S (z i))
      (Measure.infinitePi (fun _ : ι => ν.prod η)) (Measure.infinitePi (fun _ : ι => ν)) := by
    refine ⟨measurable_pi_lambda _ (fun i => hCoord.measurable.comp (measurable_pi_apply i)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hCoord.measurable)]
    exact congrArg Measure.infinitePi (funext (fun _ : ι => hCoord.map_eq))
  exact hMap.comp (measurePreserving_pair_product_paths ν η)

theorem independent_filled_array_coupling {ι Ω β Γ : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace Γ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S : Set ℝ} (hS : MeasurableSet S) (hMass : ν S ≠ 0)
    (η : Ω → ι → ℝ)
    (hη : MeasurePreserving η Q (Measure.infinitePi (fun _ : ι => ProbabilityTheory.cond ν S)))
    (D : ℝ → β) (hD : Measurable D) (d : β) (hConstant : ∀ x ∈ S, D x = d)
    (G : Ω → Γ) (hG : Measurable G) :
    let P := (Measure.infinitePi (fun _ : ι => ν)).prod Q
    let X := fun z : (ι → ℝ) × Ω => reconstructArray S (z.1, η z.2)
    MeasurePreserving X P (Measure.infinitePi (fun _ : ι => ν)) ∧
      IndepFun (fun z => fun i => D (X z i)) (fun z => G z.2) P ∧
      ∀ᵐ z ∂P, (fun i => D (X z i)) = fun i => D (z.1 i) := by
  dsimp only
  let ηLaw := ProbabilityTheory.cond ν S
  letI : IsProbabilityMeasure ηLaw := cond_isProbabilityMeasure hMass
  let P := (Measure.infinitePi (fun _ : ι => ν)).prod Q
  have hLaw := (reconstructArray_preserves_law (ι := ι) hS hMass).comp
    ((MeasurePreserving.id (Measure.infinitePi (fun _ : ι => ν))).prod hη)
  have hSmall : ∀ᵐ ω ∂Q, ∀ i, η ω i ∈ S := by
    apply ae_all_iff.mpr
    intro i
    have hEval : MeasurePreserving (fun z : ι → ℝ => z i)
        (Measure.infinitePi (fun _ : ι => ηLaw)) ηLaw := measurePreserving_eval_infinitePi _ i
    exact (hEval.comp hη).quasiMeasurePreserving.ae (ae_cond_mem hS)
  have hData : ∀ᵐ z : (ι → ℝ) × Ω ∂P,
      (fun i => D (reconstructArray S (z.1, η z.2) i)) = fun i => D (z.1 i) := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hSmall] with z hz
    funext i
    exact reconstruction_revealed_value hConstant (hz i)
  have hDPath : Measurable (fun z : ι → ℝ => fun i => D (z i)) :=
    measurable_pi_lambda _ (fun i => hD.comp (measurable_pi_apply i))
  have hInd : IndepFun (fun z : (ι → ℝ) × Ω => fun i => D (z.1 i)) (fun z => G z.2) P :=
    indepFun_prod hDPath hG
  exact ⟨hLaw, hInd.congr (hData.mono (fun _ h => h.symm)) (ae_of_all _ (fun _ => rfl)), hData⟩

end KacFiniteMomentLimitSet
