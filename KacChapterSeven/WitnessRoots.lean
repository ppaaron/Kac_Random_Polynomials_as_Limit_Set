import KacChapterSeven.OrdinaryLayers

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem count_disjoint_lower {P : Polynomial ℝ} {A B D : Set ℝ}
    (ha : A ⊆ D) (hb : B ⊆ D) (hd : Disjoint A B) :
    realRootCount P A + realRootCount P B ≤ realRootCount P D := by
  classical
  let F := fun S : Set ℝ => P.roots.toFinset.filter (fun t => t ∈ S)
  have h : Disjoint (F A) (F B) := Finset.disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hd (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  change (F A).card + (F B).card ≤ (F D).card
  rw [← Finset.card_union_of_disjoint h]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · obtain ⟨hy,hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hy,ha hz⟩
  · obtain ⟨hy,hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hy,hb hz⟩

theorem count_many_lower {P : Polynomial ℝ} {D : Set ℝ} {S : Finset ℕ} {A : ℕ → Set ℝ}
    (ha : ∀ i ∈ S, A i ⊆ D) (hd : (↑S : Set ℕ).PairwiseDisjoint A) :
    (∑ i ∈ S, realRootCount P (A i)) ≤ realRootCount P D := by
  classical
  let F := fun i => P.roots.toFinset.filter (fun t => t ∈ A i)
  have h : (↑S : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp (hd hi hj hij) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  change (∑ i ∈ S, (F i).card) ≤ _
  rw [← Finset.card_biUnion h]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hy,hz⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hy,ha i hi hz⟩

theorem flip_has_root {P : Polynomial ℝ} {x y : ℝ} (hxy : x < y)
    (h : P.eval x * P.eval y < 0) : 1 ≤ realRootCount P (Ioo x y) := by
  have hp : P ≠ 0 := by intro e; simp [e] at h
  have he : (0:ℝ) ∈ (fun t => P.eval t) '' Ioo x y := by
    rcases mul_neg_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact intermediate_value_Ioo' hxy.le P.continuous.continuousOn ⟨hy,hx⟩
    · exact intermediate_value_Ioo hxy.le P.continuous.continuousOn ⟨hx,hy⟩
  obtain ⟨t,ht,he⟩ := he
  apply Finset.card_pos.mpr
  refine ⟨t,?_⟩
  simp only [Finset.mem_filter,Multiset.mem_toFinset]
  exact ⟨(Polynomial.mem_roots hp).mpr he,ht⟩

def activeAnnulus (G : ℕ → Set MarkColumns) (w : MarkColumns) (y : Path) (i : ℕ) :=
  {t : ℝ | w ∈ G i ∩ G (i+1) ∧ |t| ∈ Ioo (y i) (y (i+1))}

theorem count_active {P : Polynomial ℝ} {G : ℕ → Set MarkColumns} {w : MarkColumns}
    {y : Path} {i : ℕ}
    (h : w ∈ G i ∩ G (i+1) → 0 < y i ∧ y i < y (i+1) ∧ P.eval (y i) * P.eval (y (i+1)) < 0 ∧
      (w ∈ likeParity i (i+1) → P.eval (-y i) * P.eval (-y (i+1)) < 0)) :
    pairWitness G i w ≤ (realRootCount P (activeAnnulus G w y i) : ℝ) := by
  by_cases hw : w ∈ G i ∩ G (i+1)
  · obtain ⟨hp,hlt,ha,hb⟩ := h hw
    have hs : Ioo (y i) (y (i+1)) ⊆ activeAnnulus G w y i := by
      intro t ht
      exact ⟨hw,by rwa [abs_of_pos (hp.trans ht.1)]⟩
    have hn : Ioo (-y (i+1)) (-y i) ⊆ activeAnnulus G w y i := by
      intro t ht
      refine ⟨hw,?_⟩
      rw [abs_of_neg (ht.2.trans (neg_neg_of_pos hp))]
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hd : Disjoint (Ioo (y i) (y (i+1))) (Ioo (-y (i+1)) (-y i)) :=
      disjoint_left.mpr fun _ hx hy => by linarith [hx.1,hy.2]
    rw [pairWitness,indicator_of_mem hw]
    by_cases hq : w ∈ likeParity i (i+1)
    · rw [indicator_of_mem (show w ∈ G i ∩ G (i+1) ∩ likeParity i (i+1) from ⟨hw,hq⟩)]
      have hf := flip_has_root (P := P) (neg_lt_neg hlt) (by rw [mul_comm]; exact hb hq)
      exact_mod_cast (Nat.add_le_add (flip_has_root hlt ha) hf).trans
        (count_disjoint_lower hs hn hd)
    · rw [indicator_of_notMem (show w ∉ G i ∩ G (i+1) ∩ likeParity i (i+1) from fun h => hq h.2),
        add_zero]
      exact_mod_cast (flip_has_root hlt ha).trans (realRootCount_mono _ hs)
  · rw [pairWitness,indicator_of_notMem hw,indicator_of_notMem
      (show w ∉ G i ∩ G (i+1) ∩ likeParity i (i+1) from fun h => hw h.1),zero_add]
    exact Nat.cast_nonneg _

end KacChapterSeven
