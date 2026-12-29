import KacChapterSeven.GroupSeparation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {ι : Type}

def windowLeft (x d : ι → ℕ) (i : ι) := x i - d i
def windowRight (x d : ι → ℕ) (i : ι) := x i + d i + 1
def windowPrice (M : ℕ) (d : ι → ℕ) (w : ι → ℝ) (i : ι) :=
  (↑(4*d i/M+1 : ℕ):ℝ)*w i

theorem select_windows {S : Finset ι} {x : ι → ℕ} {M : ℕ} (hs : SeparatedIndices S x M)
    (hm : 0 < M) (d : ι → ℕ) (w : ι → ℝ) (hn : ∀ i ∈ S, 0 ≤ w i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, w i ≤ w j → d i ≤ d j) :
    ∃ U ⊆ S, NoOverlap (windowLeft x d) (windowRight x d) U ∧
      (∑ i ∈ S, w i) ≤ ∑ i ∈ U, windowPrice M d w i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · exact ⟨∅,Finset.empty_subset _,by simp [NoOverlap,he]⟩
    obtain ⟨i,hi,hw⟩ := S.exists_max_image w he
    let A := S.filter fun j => x i ≤ x j + 2*d i ∧ x j ≤ x i + 2*d i
    let B := S \ A
    have ha : A ⊆ S := Finset.filter_subset _ _
    have hb : B ⊆ S := Finset.sdiff_subset
    have hia : i ∈ A := Finset.mem_filter.mpr ⟨hi,by omega⟩
    have hib : i ∉ B := fun h => (Finset.mem_sdiff.mp h).2 hia
    have hcard : A.card ≤ 4*d i/M+1 := by
      have ht : SeparatedIndices A x M := fun _ hj _ hk => hs _ (ha hj) _ (ha hk)
      apply ht.interval hm (a:=x i-2*d i)
      intro j hj
      have := (Finset.mem_filter.mp hj).2
      omega
    have hsum : (∑ j ∈ A, w j) ≤ windowPrice M d w i := by
      refine (Finset.sum_le_sum (g:=fun _ => w i) (fun j hj => hw j (ha hj))).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hn _ hi)
    obtain ⟨U,hu,hf,hc⟩ := ih B ⟨hb,fun h => hib (h hi)⟩
      (fun _ hj _ hk => hs _ (hb hj) _ (hb hk)) (fun _ hj => hn _ (hb hj))
      (fun _ hj _ hk => hd _ (hb hj) _ (hb hk))
    have he' (j) (hj : j ∈ U) : windowRight x d i ≤ windowLeft x d j ∨
        windowRight x d j ≤ windowLeft x d i := by
      obtain ⟨hj',hj''⟩ := Finset.mem_sdiff.mp (hu hj)
      have h : ¬(x i ≤ x j + 2*d i ∧ x j ≤ x i + 2*d i) :=
        fun h => hj'' (Finset.mem_filter.mpr ⟨hj',h⟩)
      have := hd j hj' i hi (hw j hj')
      unfold windowLeft windowRight
      omega
    refine ⟨insert i U,Finset.insert_subset hi (hu.trans hb),?_,?_⟩
    · intro j hj k hk hjk h
      rcases Finset.mem_insert.mp hj with rfl|hj' <;> rcases Finset.mem_insert.mp hk with rfl|hk'
      · contradiction
      · have := he' k hk'
        unfold windowLeft windowRight at *
        omega
      · have := he' j hj'
        unfold windowLeft windowRight at *
        omega
      exact hf j hj' k hk' hjk h
    rw [Finset.sum_insert (fun hh => hib (hu hh))]
    exact (Finset.sum_sdiff (f:=w) ha).symm.trans_le ((add_le_add hc hsum).trans_eq (add_comm _ _))

end KacChapterSeven
