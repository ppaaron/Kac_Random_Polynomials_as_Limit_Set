import KacChapterSeven.GapCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem infinite_row_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : ℕ → Measure α} {ν : ℕ → Measure β} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ℕ → α → β} (hf : ∀ i, MeasurePreserving (f i) (μ i) (ν i)) :
    MeasurePreserving (fun x : ℕ → α => fun i => f i (x i))
      (Measure.infinitePi μ) (Measure.infinitePi ν) := by
  refine ⟨measurable_pi_lambda _ (fun i => (hf i).measurable.comp (measurable_pi_apply i)),?_⟩
  have h := Measure.infinitePi_map_pi μ (f:=f) (fun i => (hf i).measurable)
  simp_rw [(fun i => (hf i).map_eq)] at h
  exact h

theorem select_rows_law {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : ℕ → ℕ) :
    MeasurePreserving (fun z : ℕ → ℕ → α => fun i => z (f i) i)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν)
      (Measure.infinitePi fun _ : ℕ => ν) := by
  let e := MeasurableEquiv.piCurry (fun _ _ : ℕ => α)
  let X := fun (z : GridIndex → α) (i : ℕ) => z ⟨f i,i⟩
  let P := Measure.infinitePi fun _ : GridIndex => ν
  let R := Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν
  have he : MeasurePreserving e P R :=
    ⟨e.measurable,Measure.infinitePi_map_piCurry (fun _ _ : ℕ => ν)⟩
  have hi : iIndepFun (fun i : GridIndex => fun z : GridIndex → α => z i) P :=
    iIndepFun_infinitePi (X:=fun _ => id) (P:=fun _ => ν) (fun _ => measurable_id)
  have hf : Function.Injective (fun i : ℕ => (⟨f i,i⟩ : GridIndex)) :=
    fun _ _ h => congrArg (fun p : GridIndex => p.2) h
  have hx : iIndepFun (fun i z => X z i) P := hi.precomp hf
  have hm (i : ℕ) : Measurable (fun z => X z i) := measurable_pi_apply _
  have hp : MeasurePreserving X P (Measure.infinitePi fun _ : ℕ => ν) := by
    refine ⟨measurable_pi_lambda _ hm,?_⟩
    have hl (i : ℕ) : P.map (fun z => X z i) = ν :=
      (measurePreserving_eval_infinitePi (fun _ : GridIndex => ν) ⟨f i,i⟩).map_eq
    have hh := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hx
    simp_rw [hl] at hh
    exact hh
  exact hp.comp (MeasurePreserving.symm e he)

end KacChapterSeven
