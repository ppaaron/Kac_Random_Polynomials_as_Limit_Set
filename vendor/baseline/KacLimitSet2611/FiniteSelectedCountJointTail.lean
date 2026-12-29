import KacLimitSet2611.FiniteCountJointTail

/-! Transfer the count-budget estimate to a finite set of band indices. -/
open MeasureTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_sum_finset_count_ge_of_joint_threshold_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h₀ T : ℕ} (hT : h₀≤T) (S : Finset ℕ)
    (X : ℕ → Ω → ℕ) (G : Set Ω) {L : ℝ} (hL : 0 ≤ L)
    (htail : ∀ z : S → Fin (T+1), (∀ i,z i=0 ∨ h₀≤(z i).val) →
      μ.real (G∩{ω | ∀ i : S,(z i).val≤X i ω}) ≤ Real.exp (-(L*(∑ i,((z i).val:ℝ))))) :
    μ.real (G∩{ω | T+S.card*h₀≤∑ i∈S,X i ω}) ≤
      ((T:ℝ)+1)^S.card*Real.exp (-(L*(T:ℝ))) := by
  let e := (S.orderIsoOfFin (k:=S.card) rfl).toEquiv
  let Y (j : Fin S.card) := X (e j)
  have hsub (z : Fin S.card → Fin (T+1)) (hz : ∀ i,z i=0 ∨ h₀≤(z i).val) :
      μ.real (G∩{ω | ∀ i,(z i).val≤Y i ω}) ≤ Real.exp (-(L*(∑ i,((z i).val:ℝ)))) := by
    let u (i : S) := z (e.symm i)
    have he : {ω | ∀ i,(z i).val≤Y i ω} = {ω | ∀ i : S,(u i).val≤X i ω} := by
      ext ω
      simp only [Set.mem_setOf_eq,Y,u]
      exact ⟨fun h i => by simpa only [e.apply_symm_apply] using h (e.symm i),
        fun h i => by simpa only [e.symm_apply_apply] using h (e i)⟩
    have hsum : (∑ i : S,((u i).val:ℝ))=∑ i : Fin S.card,((z i).val:ℝ) :=
      e.symm.sum_comp (fun i => ((z i).val:ℝ))
    rw [he,←hsum]
    exact htail u (fun i => hz (e.symm i))
  have h := measureReal_sum_count_ge_le_of_joint_threshold_bound hT Y G hL hsub
  have he : {ω | T+S.card*h₀≤∑ i,Y i ω}={ω | T+S.card*h₀≤∑ i∈S,X i ω} := by
    ext ω
    have h₁ : (∑ i : Fin S.card,Y i ω)=∑ i : S,X i ω := e.sum_comp (fun i => X i ω)
    have h₂ := h₁.trans (Finset.sum_coe_sort S (fun i => X i ω))
    simp only [Set.mem_setOf_eq,h₂]
  rwa [he] at h

end KacLimitSet2611

