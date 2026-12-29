import KacChapterSeven.TrialTilt
import KacLimitSet2611.KacMainWindowC1Comparison

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem sum_half_open {S : Set ℝ} (hS : S.Finite)
    (x : ℕ → ℝ) (hx : Monotone x) (m : ℕ) :
    (Ioc (x 0) (x m) ∩ S).ncard =
      ∑ j ∈ Finset.range m, (Ioc (x j) (x (j+1)) ∩ S).ncard := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ←ihm]
    have h := Ioc_union_Ioc_eq_Ioc (hx (Nat.zero_le m)) (hx (Nat.le_succ m))
    rw [←h, union_inter_distrib_right]
    exact ncard_union_eq ((Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_left inter_subset_left)
      (hS.subset inter_subset_right) (hS.subset inter_subset_right)

theorem lower_partition {S T : Set ℝ} (hS : S.Finite) (hT : T.Finite)
    (x : ℕ → ℝ) (hx : Monotone x) (m q : ℕ) (bad : Finset ℕ)
    (h : ∀ j < m, j ∉ bad →
      (Ioc (x j) (x (j+1)) ∩ S).ncard ≤ (Ioc (x j) (x (j+1)) ∩ T).ncard)
    (hc : ∀ j < m, (Ioc (x j) (x (j+1)) ∩ S).ncard ≤ q) :
    (Icc (x 0) (x m) ∩ S).ncard ≤ (Icc (x 0) (x m) ∩ T).ncard + 1 + q*bad.card := by
  let f (i : ℕ) := (Ioc (x i) (x (i+1)) ∩ S).ncard
  let g (i : ℕ) := (Ioc (x i) (x (i+1)) ∩ T).ncard
  have hl : (Icc (x 0) (x m) ∩ S).ncard ≤ 1 + ∑ j ∈ Finset.range m, f j := by
    rw [show (∑ j ∈ Finset.range m, f j) = (Ioc (x 0) (x m) ∩ S).ncard from
      (sum_half_open hS x hx m).symm]
    have he : Icc (x 0) (x m) ∩ S ⊆ {x 0} ∪ (Ioc (x 0) (x m) ∩ S) := by
      rintro u ⟨⟨hu,hv⟩,hs⟩
      rcases hu.eq_or_lt with rfl|hl
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hl,hv⟩,hs⟩
    have hu := (ncard_le_ncard he ((finite_singleton _).union
      (hS.subset inter_subset_right))).trans (ncard_union_le _ _)
    simpa only [ncard_singleton] using hu
  have hr : (∑ j ∈ Finset.range m, g j) ≤ (Icc (x 0) (x m) ∩ T).ncard := by
    rw [show (∑ j ∈ Finset.range m, g j) = (Ioc (x 0) (x m) ∩ T).ncard from
      (sum_half_open hT x hx m).symm]
    exact ncard_le_ncard (inter_subset_inter Ioc_subset_Icc_self (Subset.refl _))
      (hT.subset inter_subset_right)
  have hv (j : ℕ) (hj : j ∈ Finset.range m) : f j ≤ g j + if j ∈ bad then q else 0 := by
    split_ifs with hb
    · exact (hc j (Finset.mem_range.mp hj)).trans (Nat.le_add_left _ _)
    · rw [add_zero]
      exact h j (Finset.mem_range.mp hj) hb
  have ht := Finset.sum_le_sum hv
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm] at ht
  have hq := Nat.mul_le_mul_left q (Finset.card_le_card (show
    (Finset.range m).filter (fun j => j ∈ bad) ⊆ bad from fun j hj => (Finset.mem_filter.mp hj).2))
  omega

end KacChapterSeven
