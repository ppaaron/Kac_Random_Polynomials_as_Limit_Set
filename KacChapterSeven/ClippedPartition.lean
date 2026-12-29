import KacChapterSeven.LowerPartition

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem clipped_partition {S T : Set ℝ} (hS : S.Finite) (hT : T.Finite)
    (x : ℕ → ℝ) (hx : Monotone x) (m q : ℕ) (bad : Finset ℕ) {b : ℝ}
    (hb : b ∈ Icc (x 0) (x m))
    (h : ∀ j < m, j ∉ bad → x (j+1) ≤ b →
      (Ioc (x j) (x (j+1)) ∩ S).ncard ≤ (Ioc (x j) (x (j+1)) ∩ T).ncard)
    (hc : ∀ j < m, (Ioc (x j) (x (j+1)) ∩ S).ncard ≤ q) :
    (Icc (x 0) b ∩ S).ncard ≤ (Icc (x 0) b ∩ T).ncard + 1 + q*(bad.card+1) := by
  classical
  let y (i : ℕ) := min (x i) b
  let mid := (Finset.range m).filter (fun j => x j < b ∧ b < x (j+1))
  have hsmall : mid.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    apply le_antisymm
    · exact le_of_not_gt fun hlt => hj'.2.not_ge ((hx (Nat.succ_le_of_lt hlt)).trans hi'.1.le)
    · exact le_of_not_gt fun hlt => hi'.2.not_ge ((hx (Nat.succ_le_of_lt hlt)).trans hj'.1.le)
  have hg (j : ℕ) (hj : j < m) (hbad : j ∉ bad ∪ mid) :
      (Ioc (y j) (y (j+1)) ∩ S).ncard ≤ (Ioc (y j) (y (j+1)) ∩ T).ncard := by
    by_cases h₁ : b ≤ x j
    · simp [y,min_eq_right h₁,min_eq_right (h₁.trans (hx (Nat.le_succ j)))]
    have h₂ := lt_of_not_ge h₁
    have h₃ : x (j+1) ≤ b := le_of_not_gt (fun hl => hbad
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,h₂,hl⟩)))
    simp only [y,min_eq_left h₂.le,min_eq_left h₃]
    exact h j hj (fun hmem => hbad (Finset.mem_union_left _ hmem)) h₃
  have hu (j : ℕ) (hj : j < m) : (Ioc (y j) (y (j+1)) ∩ S).ncard ≤ q := by
    by_cases h₁ : b ≤ x j
    · simp [y,min_eq_right h₁,min_eq_right (h₁.trans (hx (Nat.le_succ j)))]
    have he : y j = x j := min_eq_left (lt_of_not_ge h₁).le
    rw [he]
    apply le_trans _ (hc j hj)
    exact ncard_le_ncard (inter_subset_inter (Ioc_subset_Ioc_right (min_le_left _ _)) (Subset.refl _))
      (hS.subset inter_subset_right)
  have hd := lower_partition hS hT y (hx.min monotone_const) m q (bad ∪ mid) hg hu
  rw [show y 0=x 0 from min_eq_left hb.1,show y m=b from min_eq_right hb.2] at hd
  exact hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left q
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hsmall _))) _)

end KacChapterSeven
