import Mathlib

set_option autoImplicit false

/-! Independent filling of holes: reconstruction from independent revealed
data and a draw from the small-coefficient conditional law preserves the
original law. Revealed observables remain independent of any coupled
auxiliary variables attached only to the filled sample. -/

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

noncomputable def conditionalReconstruct (S : Set ℝ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact if z.1 ∈ S then z.2 else z.1

theorem conditionalReconstruct_measurable {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (conditionalReconstruct S) := by
  classical
  exact Measurable.ite (hS.preimage measurable_fst) measurable_snd measurable_fst

theorem conditionalReconstruct_preserves_law
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Set ℝ}
    (hS : MeasurableSet S) (hMass : ν S ≠ 0) :
    MeasurePreserving (conditionalReconstruct S) (ν.prod (ProbabilityTheory.cond ν S)) ν := by
  classical
  let η := ProbabilityTheory.cond ν S
  letI : IsProbabilityMeasure η := cond_isProbabilityMeasure hMass
  have hMeas := conditionalReconstruct_measurable hS
  refine ⟨hMeas, ?_⟩
  apply Measure.ext
  intro A hA
  have hPre : (conditionalReconstruct S) ⁻¹' A = (S ×ˢ A) ∪ ((Sᶜ ∩ A) ×ˢ (univ : Set ℝ)) := by
    ext z
    by_cases hz : z.1 ∈ S <;> simp [conditionalReconstruct, hz]
  have hDis : Disjoint (S ×ˢ A) ((Sᶜ ∩ A) ×ˢ (univ : Set ℝ)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hz'.1.1 hz.1
  rw [Measure.map_apply hMeas hA, hPre, measure_union hDis ((hS.compl.inter hA).prod MeasurableSet.univ)]
  simp only [Measure.prod_prod, measure_univ, mul_one]
  rw [mul_comm (ν S) (η A), cond_mul_eq_inter hS A ν, inter_comm S A, inter_comm Sᶜ A]
  exact measure_inter_add_diff A hS

theorem reconstruction_revealed_value
    {β : Type*} {S : Set ℝ} {D : ℝ → β} {d : β}
    (hConstant : ∀ x ∈ S, D x = d) {z : ℝ × ℝ} (hz : z.2 ∈ S) :
    D (conditionalReconstruct S z) = D z.1 := by
  classical
  by_cases hx : z.1 ∈ S
  · rw [conditionalReconstruct, if_pos hx, hConstant z.2 hz, hConstant z.1 hx]
  · rw [conditionalReconstruct, if_neg hx]

theorem conditional_reconstruction_independent_auxiliary
    {Ω β Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace Γ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S : Set ℝ} (hS : MeasurableSet S) (hMass : ν S ≠ 0)
    (η : Ω → ℝ) (hη : MeasurePreserving η Q (ProbabilityTheory.cond ν S))
    (D : ℝ → β) (hD : Measurable D) (d : β) (hConstant : ∀ x ∈ S, D x = d)
    (G : Ω → Γ) (hG : Measurable G) :
    MeasurePreserving (fun z : ℝ × Ω => conditionalReconstruct S (z.1, η z.2)) (ν.prod Q) ν ∧
      IndepFun (fun z : ℝ × Ω => D (conditionalReconstruct S (z.1, η z.2)))
        (fun z => G z.2) (ν.prod Q) ∧
      ∀ᵐ z : ℝ × Ω ∂ν.prod Q, D (conditionalReconstruct S (z.1, η z.2)) = D z.1 := by
  have hLaw : MeasurePreserving (fun z : ℝ × Ω => conditionalReconstruct S (z.1, η z.2)) (ν.prod Q) ν :=
    (conditionalReconstruct_preserves_law hS hMass).comp ((MeasurePreserving.id ν).prod hη)
  have hSmall : ∀ᵐ ω ∂Q, η ω ∈ S := hη.quasiMeasurePreserving.ae (ae_cond_mem hS)
  have hData : ∀ᵐ z : ℝ × Ω ∂ν.prod Q, D (conditionalReconstruct S (z.1, η z.2)) = D z.1 := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hSmall] with z hz
    exact reconstruction_revealed_value hConstant hz
  have hInd : IndepFun (fun z : ℝ × Ω => D z.1) (fun z => G z.2) (ν.prod Q) := indepFun_prod hD hG
  exact ⟨hLaw, hInd.congr (hData.mono (fun _ h => h.symm)) (ae_of_all _ (fun _ => rfl)), hData⟩

end KacFiniteMomentLimitSet
