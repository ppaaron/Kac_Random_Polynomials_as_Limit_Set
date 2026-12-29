import KacLimitSet2611.ReturnSubsequence

/-! Distinct real-root counts, with count zero for the zero polynomial as in
Section 1.2 of the manuscript. Endpoints -1 and 1 belong to the inner interval. -/

open Finset

namespace KacLimitSet2611

set_option backward.isDefEq.respectTransparency false

noncomputable def realRootCount (p : Polynomial ℝ) (A : Set ℝ) : ℕ := by
  classical
  exact (p.roots.toFinset.filter (fun x => x ∈ A)).card

theorem realRootCount_zero (A : Set ℝ) : realRootCount 0 A = 0 := by
  simp [realRootCount]

theorem realRootCount_univ (p : Polynomial ℝ) :
    realRootCount p Set.univ = p.roots.toFinset.card := by
  simp [realRootCount]

theorem realRootCount_mono (p : Polynomial ℝ) {A B : Set ℝ} (hAB : A ⊆ B) :
    realRootCount p A ≤ realRootCount p B := by
  classical
  apply card_le_card
  intro x hx
  obtain ⟨hroot, hxA⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hroot, hAB hxA⟩

theorem realRootCount_eq_zero_of_no_roots {p : Polynomial ℝ} {A : Set ℝ}
    (hno : ∀ x ∈ A, ¬ p.IsRoot x) : realRootCount p A = 0 := by
  classical
  unfold realRootCount
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro x hx hxA
  exact hno x hxA (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))

theorem realRootCount_inner_add_exterior (p : Polynomial ℝ) :
    realRootCount p Set.univ = realRootCount p (Set.Icc (-1) 1) +
      realRootCount p {x | 1 < |x|} := by
  classical
  have hpred (x : ℝ) : (¬ x ∈ Set.Icc (-1 : ℝ) 1) ↔ 1 < |x| := by
    simp only [Set.mem_Icc, ← abs_le, not_le]
  have hfilters :
      p.roots.toFinset.filter (fun x => ¬ x ∈ Set.Icc (-1 : ℝ) 1) =
        p.roots.toFinset.filter (fun x => x ∈ {y : ℝ | 1 < |y|}) := by
    ext x
    simp only [mem_filter, Set.mem_setOf_eq, hpred]
  have hcard := card_filter_add_card_filter_not (s := p.roots.toFinset)
    (fun x : ℝ => x ∈ Set.Icc (-1 : ℝ) 1)
  rw [hfilters] at hcard
  rw [realRootCount_univ]
  unfold realRootCount
  convert hcard.symm using 2
  congr 1
  ext x
  simp [Set.mem_Icc]

theorem realRootCount_eq_inner_of_no_exterior {p : Polynomial ℝ}
    (hno : ∀ x : ℝ, 1 < |x| → ¬ p.IsRoot x) :
    realRootCount p Set.univ = realRootCount p (Set.Icc (-1) 1) := by
  have hzero : realRootCount p {x : ℝ | 1 < |x|} = 0 :=
    realRootCount_eq_zero_of_no_roots (A := {x : ℝ | 1 < |x|}) hno
  rw [realRootCount_inner_add_exterior, hzero, Nat.add_zero]

end KacLimitSet2611
