import Mathlib

/-! A finite product of section bounds along increasing disjoint
coefficient blocks. Each preceding event is determined by the new prefix. -/
open MeasureTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_iInter_prefix_events_le_prod
    {Ω ι : Type*} [LinearOrder ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (R : Finset ι) (a b : ι → ℕ)
    (E : ∀ r,Set (Finset.range (b r) → ℝ)) (hE : ∀ r,MeasurableSet (E r))
    (p : ι → ℝ) (hp : ∀ r,0≤p r)
    (hOrder : ∀ r∈R,∀ s∈R,r < s → b r≤a s)
    (hStep : ∀ r∈R, ∀ A : Set (Finset.range (a r) → ℝ), MeasurableSet A →
      μ.real ((fun ω (i : Finset.range (a r)) => ξ i ω) ⁻¹' A ∩
        (fun ω (i : Finset.range (b r)) => ξ i ω) ⁻¹' E r) ≤
        p r*μ.real ((fun ω (i : Finset.range (a r)) => ξ i ω) ⁻¹' A)) :
    μ.real (⋂ r∈R,(fun ω (i : Finset.range (b r)) => ξ i ω) ⁻¹' E r) ≤
      ∏ r∈R,p r := by
  classical
  let F (r : ι) : Set Ω := (fun ω (i : Finset.range (b r)) => ξ i ω) ⁻¹' E r
  suffices h : ∀ T⊆R, μ.real (⋂ r∈T,F r)≤∏ r∈T,p r from h R (by rfl)
  intro T
  induction T using Finset.strongInductionOn
  rename_i T ih
  intro hTR
  by_cases hT : T.Nonempty
  · let r := T.max' hT
    have hr : r∈T := Finset.max'_mem T hT
    let U := T.erase r
    have hUr : r∉U := Finset.notMem_erase _ _
    have hUT : U⊆T := Finset.erase_subset _ _
    have hU : U⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨hUT,fun h => hUr (h ▸ hr)⟩
    have hPrev (s : U) : b s≤a r := by
      have hsT := hUT s.property
      have hslt : (s:ι) < r := lt_of_le_of_ne (Finset.le_max' T s hsT)
        (Finset.mem_erase.mp s.property).1
      exact hOrder s (hTR hsT) r (hTR hr) hslt
    let Fπ (s : U) (x : Finset.range (a r) → ℝ) (i : Finset.range (b s)) :=
      x ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp i.property).trans_le (hPrev s))⟩
    have hm (s : U) : Measurable (Fπ s) :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
    let A := ⋂ s : U,Fπ s ⁻¹' E s
    have hA : MeasurableSet A := MeasurableSet.iInter (fun s : U => (hE s).preimage (hm s))
    let V (ω : Ω) (i : Finset.range (a r)) := ξ i ω
    have hAv : V ⁻¹' A=⋂ s∈U,F s := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_iInter,A,Fπ,V,F]
      exact ⟨fun h i hi => h ⟨i,hi⟩,fun h s => h s s.property⟩
    have hEq : (⋂ s∈T,F s)=V ⁻¹' A∩F r := by
      rw [hAv]
      have hIns : insert r U=T := Finset.insert_erase hr
      conv_lhs => rw [←hIns]
      ext ω
      simp only [Set.mem_iInter,Set.mem_inter_iff,Finset.mem_insert]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inr hi),h r (Or.inl rfl)⟩,
        fun h i hi => hi.elim (fun he => he.symm ▸ h.2) (h.1 i)⟩
    rw [hEq]
    have ht := hStep r (hTR hr) A hA
    change μ.real (V ⁻¹' A∩F r) ≤ p r*μ.real (V ⁻¹' A) at ht
    refine ht.trans ?_
    rw [hAv]
    refine (mul_le_mul_of_nonneg_left (ih U hU (hUT.trans hTR)) (hp r)).trans_eq ?_
    rw [←Finset.prod_insert hUr,Finset.insert_erase hr]
  · rcases Finset.not_nonempty_iff_eq_empty.mp hT with rfl
    simp

end KacLimitSet2611

