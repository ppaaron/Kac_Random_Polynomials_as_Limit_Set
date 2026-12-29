import Mathlib

/-! Greedy selection of noninterfering events when the full weight charged
to every possible choice is bounded by its weight times a fixed constant. -/
open Finset Set
open scoped BigOperators

namespace KacLimitSet2611

theorem exists_pairwise_selected_with_total_charge
    {ι : Type*} (S : Finset ι) (bad : ι → ι → Prop) [DecidableRel bad]
    (hrefl : ∀ i,bad i i) (hsymm : Symmetric bad)
    (w charge : ι → ℝ) (hw : ∀ i,0≤w i)
    (hcharge : ∀ i∈S, (∑ j ∈ S.filter (fun j => bad i j ∧ w j≤w i),w j)≤charge i) :
    ∃ U ⊆ S, (↑U : Set ι).Pairwise (fun i j => ¬bad i j) ∧
      (∑ i∈S,w i)≤(∑ i∈U,charge i) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i R ih
  by_cases hR : R.Nonempty
  · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image R w hR
    let A := R.filter (bad i)
    let B := R.filter (fun j => ¬ bad i j)
    have hBR : B⊆R := Finset.filter_subset _ _
    have hBi : i∉B := fun h => (Finset.mem_filter.mp h).2 (hrefl i)
    have hB : B⊂R := Finset.ssubset_iff_subset_ne.mpr ⟨hBR,fun e => hBi (e ▸ hi)⟩
    have hch (j : ι) (hj : j∈B) :
        (∑ k ∈ B.filter (fun k => bad j k ∧ w k≤w j),w k)≤charge j := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hw k)).trans
        (hcharge j (hBR hj))
      intro k hk
      exact Finset.mem_filter.mpr ⟨hBR (Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩
    obtain ⟨U,hUB,hpair,hmass⟩ := ih B hB hch
    have hiU : i∉U := fun h => hBi (hUB h)
    have hA : (∑ j∈A,w j)≤charge i := by
      have he : A=R.filter (fun j => bad i j ∧ w j≤w i) := by
        ext j
        simp only [A,Finset.mem_filter]
        exact ⟨fun h => ⟨h.1,h.2,hmax j h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩
      rw [he]
      exact hcharge i hi
    refine ⟨insert i U,Finset.insert_subset_iff.mpr ⟨hi,hUB.trans hBR⟩,?_,?_⟩
    · intro j hj k hk hjk
      change j∈insert i U at hj
      change k∈insert i U at hk
      by_cases hji : j=i
      · subst j
        have hkU := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
        exact (Finset.mem_filter.mp (hUB hkU)).2
      · have hjU := (Finset.mem_insert.mp hj).resolve_left hji
        by_cases hki : k=i
        · rw [hki]
          exact fun h => (Finset.mem_filter.mp (hUB hjU)).2 (hsymm h)
        · exact hpair hjU ((Finset.mem_insert.mp hk).resolve_left hki) hjk
    · calc
        _ = (∑ j∈A,w j)+(∑ j∈B,w j) :=
          (Finset.sum_filter_add_sum_filter_not R (bad i) w).symm
        _ ≤ charge i+(∑ j∈U,charge j) := add_le_add hA hmass
        _ = _ := by rw [Finset.sum_insert hiU]
  · have he : R=∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    subst R
    exact ⟨∅,Finset.Subset.rfl,by simp,by simp⟩

end KacLimitSet2611

