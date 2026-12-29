import KacChapterSeven.FlagPattern

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def FlagWindow (u v : ℕ) (E : Set MarkTable) : Prop :=
  ∃ S : Finset MarkIndex, UsesFlags S E ∧ ∀ i ∈ S, i.1 ∈ Finset.Ico u v

theorem FlagWindow.meas {u v : ℕ} {E : Set MarkTable} (h : FlagWindow u v E) :
    MeasurableSet E := by
  obtain ⟨_,hs,_⟩ := h
  exact hs.meas

theorem FlagWindow.empty (u v : ℕ) : FlagWindow u v ∅ :=
  ⟨∅,fun _ _ _ => Iff.rfl,by simp⟩

theorem FlagWindow.union {u v : ℕ} {E F : Set MarkTable} (h : FlagWindow u v E)
    (g : FlagWindow u v F) : FlagWindow u v (E ∪ F) := by
  obtain ⟨S,hs,hb⟩ := h
  obtain ⟨T,ht,hc⟩ := g
  refine ⟨S ∪ T,fun x y he => or_congr
      ((hs.mono Finset.subset_union_left) x y he) ((ht.mono Finset.subset_union_right) x y he),?_⟩
  exact fun j hj => (Finset.mem_union.mp hj).elim (hb j) (hc j)

variable {ι : Type} {m : Path} {u v : ι → ℕ} {I : Finset ι} {E : ι → Set MarkTable}

theorem FlagWindow.joint (hm : ∀ i, 2 ≤ m i) (h : ∀ i ∈ I, FlagWindow (u i) (v i) (E i))
    (hs : NoOverlap u v I) :
    (tableLaw m).real (eventIntersection E I) = ∏ i ∈ I, (tableLaw m).real (E i) := by
  classical
  letI := table_probability hm
  induction I using Finset.induction_on with
  | empty => simp [eventIntersection]
  | @insert i I hi ih =>
    have hI : I ⊆ insert i I := Finset.subset_insert _ _
    have hh := Finset.mem_insert_self i I
    obtain ⟨S,hE,hS⟩ := h i hh
    have ht (j) (hj : j ∈ I) := h j (hI hj)
    unfold FlagWindow at ht
    choose! T hT hU using ht
    have hf : UsesFlags (I.biUnion T) (eventIntersection E I) := by
      intro x y he
      simp only [eventIntersection,mem_iInter]
      exact forall_congr' fun j => forall_congr' fun hj =>
        (hT j hj).mono (Finset.subset_biUnion_of_mem T hj) x y he
    have hd : Disjoint S (I.biUnion T) := by
      apply Finset.disjoint_left.mpr
      intro b hb hb'
      obtain ⟨j,hj,hb''⟩ := Finset.mem_biUnion.mp hb'
      have hij : i ≠ j := by rintro rfl; contradiction
      have ha := Finset.mem_Ico.mp (hS b hb)
      have ha' := Finset.mem_Ico.mp (hU j hj b hb'')
      rcases le_total (u i) (u j) with ht'|ht'
      · have := hs i hh j (hI hj) hij ht'; omega
      have := hs j (hI hj) i hh hij.symm ht'; omega
    have he : eventIntersection E (insert i I) = E i ∩ eventIntersection E I := by
      ext; simp [eventIntersection]
    rw [he,hE.independent hm hf hd,Finset.prod_insert hi,
      ih (fun _ hj => h _ (hI hj)) (fun _ hj _ hk => hs _ (hI hj) _ (hI hk))]

end KacChapterSeven
