import KacFiniteMomentLimitSet.HeterogeneousProductPairing
import KacFiniteMomentLimitSet.ConditionalFilling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

noncomputable def reconstructHeterogeneousArray {ι : Type*}
    (S : ι → Set ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i => conditionalReconstruct (S i) (z.1 i, z.2 i)

theorem reconstructHeterogeneousArray_measurable {ι : Type*} {S : ι → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) : Measurable (@reconstructHeterogeneousArray ι S) :=
  measurable_pi_lambda _ (fun i => (conditionalReconstruct_measurable (hS i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem reconstructHeterogeneousArray_preserves_law {ι : Type*}
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] {S : ι → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) (hMass : ∀ i, ν i (S i) ≠ 0) :
    MeasurePreserving (reconstructHeterogeneousArray S)
      ((Measure.infinitePi ν).prod (Measure.infinitePi (fun i => ProbabilityTheory.cond (ν i) (S i))))
      (Measure.infinitePi ν) := by
  let η (i : ι) := ProbabilityTheory.cond (ν i) (S i)
  letI : ∀ i, IsProbabilityMeasure (η i) := fun i => cond_isProbabilityMeasure (hMass i)
  have hCoord (i : ι) := conditionalReconstruct_preserves_law (hS i) (hMass i)
  have hMap : MeasurePreserving
      (fun z : ι → ℝ × ℝ => fun i => conditionalReconstruct (S i) (z i))
      (Measure.infinitePi (fun i => (ν i).prod (η i))) (Measure.infinitePi ν) := by
    refine ⟨measurable_pi_lambda _ (fun i => (hCoord i).measurable.comp (measurable_pi_apply i)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun i => (hCoord i).measurable)]
    exact congrArg Measure.infinitePi (funext (fun i => (hCoord i).map_eq))
  exact hMap.comp (measurePreserving_pair_heterogeneous_product_paths ν η)

theorem heterogeneous_revealed_data_preserved
    {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] {S : ι → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) (hMass : ∀ i, ν i (S i) ≠ 0)
    (D : ι → ℝ → β) (hD : ∀ i, Measurable (D i)) (d : ι → β)
    (hConstant : ∀ i x, x ∈ S i → D i x = d i) :
    let P := (Measure.infinitePi ν).prod (Measure.infinitePi (fun i => ProbabilityTheory.cond (ν i) (S i)))
    (∀ᵐ z ∂P, (fun i => D i (reconstructHeterogeneousArray S z i)) = fun i => D i (z.1 i)) ∧
      IndepFun (fun z => fun i => D i (reconstructHeterogeneousArray S z i)) Prod.snd P := by
  dsimp only
  let η (i : ι) := ProbabilityTheory.cond (ν i) (S i)
  letI : ∀ i, IsProbabilityMeasure (η i) := fun i => cond_isProbabilityMeasure (hMass i)
  let P := (Measure.infinitePi ν).prod (Measure.infinitePi η)
  have hSmall : ∀ᵐ z ∂P, ∀ i, z.2 i ∈ S i := by
    apply ae_all_iff.mpr
    intro i
    have hEval : MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => z.2 i) P (η i) :=
      (measurePreserving_eval_infinitePi η i).comp measurePreserving_snd
    exact hEval.quasiMeasurePreserving.ae (ae_cond_mem (hS i))
  have hData : ∀ᵐ z ∂P, (fun i => D i (reconstructHeterogeneousArray S z i)) = fun i => D i (z.1 i) := by
    filter_upwards [hSmall] with z hz
    funext i
    exact reconstruction_revealed_value (hConstant i) (hz i)
  have hMeas : Measurable (fun x : ι → ℝ => fun i => D i (x i)) :=
    measurable_pi_lambda _ (fun i => (hD i).comp (measurable_pi_apply i))
  have hInd : IndepFun (fun z : (ι → ℝ) × (ι → ℝ) => fun i => D i (z.1 i)) Prod.snd P :=
    indepFun_prod hMeas measurable_id
  exact ⟨hData, hInd.congr (hData.mono (fun _ hz => hz.symm)) (ae_of_all _ (fun _ => rfl))⟩

end KacFiniteMomentLimitSet
