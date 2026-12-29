import Mathlib

/-! A finite joint tail bound for selected local thresholds yields a tail
bound on the total count, using a union over capped threshold assignments. -/
open MeasureTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem exists_capped_thresholds_with_large_sum {J h₀ T : ℕ} (hT : h₀≤T)
    (X : Fin J → ℕ) (hX : T+J*h₀≤∑ i,X i) :
    ∃ z : Fin J → Fin (T+1),
      (∀ i,z i=0 ∨ h₀≤(z i).val) ∧ (∀ i,(z i).val≤X i) ∧
      T≤∑ i,(z i).val := by
  classical
  let z (i : Fin J) : Fin (T+1) :=
    ⟨if h₀≤X i then min (X i) T else 0,by split <;> omega⟩
  have hz (i : Fin J) : z i=0 ∨ h₀≤(z i).val := by
    by_cases h : h₀≤X i
    · right
      simp only [z,if_pos h]
      exact le_min h hT
    · left
      exact Fin.ext (by simp [z,h])
  have hzX (i : Fin J) : (z i).val≤X i := by
    by_cases h : h₀≤X i
    · simpa only [z,if_pos h] using min_le_left (X i) T
    · simp [z,h]
  refine ⟨z,hz,hzX,?_⟩
  by_cases h : ∃ i,T≤X i
  · obtain ⟨i,hi⟩ := h
    have he : (z i).val=T := by simp [z,hT.trans hi,min_eq_right hi]
    exact he.ge.trans (Finset.single_le_sum (fun (i : Fin J) _ => Nat.zero_le (z i).val) (Finset.mem_univ i))
  push Not at h
  have hle (i : Fin J) : X i≤(z i).val+h₀ := by
    by_cases hi : h₀≤X i
    · simp [z,hi,min_eq_left (h i).le]
    · simp only [z,if_neg hi,zero_add]
      omega
  have hh := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin J))) => hle i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  change (∑ i,X i) ≤ (∑ i,(z i).val)+J*h₀ at hh
  omega

theorem measureReal_sum_count_ge_le_of_joint_threshold_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {J h₀ T : ℕ} (hT : h₀≤T) (X : Fin J → Ω → ℕ) (G : Set Ω)
    {L : ℝ} (hL : 0≤L)
    (htail : ∀ z : Fin J → Fin (T+1), (∀ i,z i=0 ∨ h₀≤(z i).val) →
      μ.real (G∩{ω | ∀ i,(z i).val≤X i ω}) ≤ Real.exp (-(L*(∑ i,((z i).val:ℝ))))) :
    μ.real (G∩{ω | T+J*h₀≤∑ i,X i ω}) ≤
      ((T:ℝ)+1)^J*Real.exp (-(L*(T:ℝ))) := by
  classical
  let E (z : Fin J → Fin (T+1)) :=
    if (∀ i,z i=0 ∨ h₀≤(z i).val) ∧ T≤∑ i,(z i).val then
      G∩{ω | ∀ i,(z i).val≤X i ω}
    else ∅
  have hsub : G∩{ω | T+J*h₀≤∑ i,X i ω} ⊆ ⋃ z,E z := by
    intro ω hω
    obtain ⟨z,hz,hX,hS⟩ := exists_capped_thresholds_with_large_sum hT _ hω.2
    apply mem_iUnion.mpr
    refine ⟨z,?_⟩
    change ω∈(if (∀ i,z i=0 ∨ h₀≤(z i).val) ∧ T≤∑ i,(z i).val then
      G∩{ω | ∀ i,(z i).val≤X i ω} else ∅)
    rw [if_pos (And.intro hz hS)]
    exact ⟨hω.1,hX⟩
  have hEach (z : Fin J → Fin (T+1)) : μ.real (E z)≤Real.exp (-(L*(T:ℝ))) := by
    by_cases h : (∀ i,z i=0 ∨ h₀≤(z i).val) ∧ T≤∑ i,(z i).val
    · unfold E
      rw [if_pos h]
      have hs : (T:ℝ)≤∑ i,((z i).val:ℝ) := by exact_mod_cast h.2
      exact (htail z h.1).trans
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs hL)))
    · unfold E
      rw [if_neg h,measureReal_empty]
      exact (Real.exp_pos _).le
  calc
    _ ≤ μ.real (⋃ z,E z) := measureReal_mono hsub
    _ ≤ ∑ z,μ.real (E z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _z : Fin J → Fin (T+1),Real.exp (-(L*(T:ℝ))) := Finset.sum_le_sum (fun z _ => hEach z)
    _ = _ := by simp

end KacLimitSet2611

