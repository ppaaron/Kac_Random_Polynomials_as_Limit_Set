import KacLimitSet2611.IntervalZeroStability
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Disjoint

/-! Agreement on the good partition cells reduces the total discrepancy
to root counts in the remaining cells and the initial endpoint. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem ncard_Ioc_inter_sum_of_monotone {S : Set ℝ} (hS : S.Finite)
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

private theorem ncard_Icc_inter_eq_initial_add_Ioc {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hab : a≤b) :
    (Icc a b ∩ S).ncard = (({a}:Set ℝ)∩S).ncard + (Ioc a b ∩ S).ncard := by
  have h : Icc a b = {a} ∪ Ioc a b := by
    ext u
    constructor
    · intro hu
      rcases eq_or_lt_of_le hu.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h,hu.2⟩
    · rintro (hu | hu)
      · have he : u=a := hu
        rw [he]
        exact ⟨le_rfl,hab⟩
      · exact ⟨hu.1.le,hu.2⟩
  rw [h,union_inter_distrib_right]
  have hd : Disjoint ({a}:Set ℝ) (Ioc a b) := by
    rw [Set.disjoint_left]
    rintro u (hu : u=a) h'
    exact (ne_of_gt h'.1) hu
  exact ncard_union_eq (hd.mono inter_subset_left inter_subset_left)
    (hS.subset inter_subset_right) (hS.subset inter_subset_right)

theorem abs_card_partition_difference_le_bad {S T : Set ℝ} (hS : S.Finite) (hT : T.Finite)
    (x : ℕ → ℝ) (hx : Monotone x) (m : ℕ) (bad : Finset ℕ)
    (h : ∀ j < m, j ∉ bad →
      (Ioc (x j) (x (j+1)) ∩ S).ncard = (Ioc (x j) (x (j+1)) ∩ T).ncard) :
    |((Icc (x 0) (x m) ∩ S).ncard:ℝ)-((Icc (x 0) (x m) ∩ T).ncard:ℝ)| ≤
      1 + ∑ j ∈ (Finset.range m).filter (fun j => j∈bad),
        (((Ioc (x j) (x (j+1)) ∩ S).ncard:ℝ)+((Ioc (x j) (x (j+1)) ∩ T).ncard:ℝ)) := by
  let l : ℝ := (({x 0} ∩ S).ncard:ℝ)
  let k : ℝ := (({x 0} ∩ T).ncard:ℝ)
  let f (j : ℕ) : ℝ := ((Ioc (x j) (x (j+1)) ∩ S).ncard:ℝ)
  let g (j : ℕ) : ℝ := ((Ioc (x j) (x (j+1)) ∩ T).ncard:ℝ)
  have h₀ (U : Set ℝ) : (({x 0} ∩ U).ncard:ℝ)≤1 := by
    have h := Set.ncard_le_ncard (inter_subset_left : {x 0} ∩ U ⊆ {x 0}) (Set.finite_singleton _)
    exact_mod_cast (by simpa only [Set.ncard_singleton] using h : ({x 0} ∩ U).ncard≤1)
  have hleft : |l-k|≤1 := abs_le.mpr ⟨
    by linarith only [show 0≤l from Nat.cast_nonneg _,h₀ T],
    by linarith only [show 0≤k from Nat.cast_nonneg _,h₀ S]⟩
  simp only [ncard_Icc_inter_eq_initial_add_Ioc hS (hx (Nat.zero_le m)),
    ncard_Icc_inter_eq_initial_add_Ioc hT (hx (Nat.zero_le m)),
    ncard_Ioc_inter_sum_of_monotone hS x hx m,ncard_Ioc_inter_sum_of_monotone hT x hx m,
    Nat.cast_add,Nat.cast_sum]
  change |(l+∑ j ∈ Finset.range m,f j)-(k+∑ j ∈ Finset.range m,g j)| ≤
    1+∑ j ∈ (Finset.range m).filter (fun j => j∈bad),(f j+g j)
  rw [show (l+∑ j ∈ Finset.range m,f j)-(k+∑ j ∈ Finset.range m,g j)=
    (l-k)+(∑ j ∈ Finset.range m,(f j-g j)) by rw [Finset.sum_sub_distrib]; ring]
  refine (abs_add_le _ _).trans (add_le_add hleft ?_)
  calc
    _ ≤ ∑ j ∈ Finset.range m, |f j-g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m, (if j∈bad then f j+g j else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hb : j∈bad
      · rw [if_pos hb]
        exact (abs_sub _ _).trans_eq (by simp [f,g])
      · rw [if_neg hb,show f j=g j from congrArg (fun n : ℕ => (n:ℝ))
          (h j (Finset.mem_range.mp hj) hb),sub_self,abs_zero]
    _ = _ := (Finset.sum_filter (s := Finset.range m) (fun j => j∈bad) (fun j => f j+g j)).symm

end KacLimitSet2611

