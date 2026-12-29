import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic

set_option autoImplicit false

open Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

private theorem partition_ncard_Ioc {S : Set ℝ} (hS : S.Finite)
    (x : ℕ → ℝ) (hx : Monotone x) (m : ℕ) :
    (Ioc (x 0) (x m) ∩ S).ncard =
      ∑ j ∈ Finset.range m, (Ioc (x j) (x (j+1)) ∩ S).ncard := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ←ihm]
    have h := Ioc_union_Ioc_eq_Ioc (hx (Nat.zero_le m)) (hx (Nat.le_succ m))
    rw [←h, union_inter_distrib_right]
    exact ncard_union_eq
      ((Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_left inter_subset_left)
      (hS.subset inter_subset_right) (hS.subset inter_subset_right)

private theorem partition_ncard_initial {S : Set ℝ} (hS : S.Finite)
    {a b : ℝ} (hab : a ≤ b) :
    (Icc a b ∩ S).ncard = (({a} : Set ℝ) ∩ S).ncard + (Ioc a b ∩ S).ncard := by
  have h : Icc a b = {a} ∪ Ioc a b := by
    ext u
    constructor
    · intro hu
      rcases eq_or_lt_of_le hu.1 with he | he
      · exact Or.inl he.symm
      · exact Or.inr ⟨he, hu.2⟩
    · rintro (hu | hu)
      · have he : u = a := hu
        rw [he]
        exact ⟨le_rfl, hab⟩
      · exact ⟨hu.1.le, hu.2⟩
  rw [h, union_inter_distrib_right]
  have hd : Disjoint ({a} : Set ℝ) (Ioc a b) := by
    rw [Set.disjoint_left]
    rintro u (hu : u = a) h'
    exact (ne_of_gt h'.1) hu
  exact ncard_union_eq (hd.mono inter_subset_left inter_subset_left)
    (hS.subset inter_subset_right) (hS.subset inter_subset_right)

theorem ncard_partition_le_of_good_cells {S T : Set ℝ} (hS : S.Finite) (hT : T.Finite)
    (x : ℕ → ℝ) (hx : Monotone x) (m : ℕ) (bad : Finset ℕ)
    (hgood : ∀ j < m, j ∉ bad →
      (Ioc (x j) (x (j+1)) ∩ T).ncard ≤ (Ioc (x j) (x (j+1)) ∩ S).ncard) :
    (Icc (x 0) (x m) ∩ T).ncard ≤ (Icc (x 0) (x m) ∩ S).ncard + 1 +
      ∑ j ∈ (Finset.range m).filter (fun j => j ∈ bad),
        (Icc (x j) (x (j+1)) ∩ T).ncard := by
  have hInitial : (({x 0} : Set ℝ) ∩ T).ncard ≤ 1 :=
    (ncard_le_ncard inter_subset_left (finite_singleton _)).trans_eq (ncard_singleton _)
  have hSum :
      (∑ j ∈ Finset.range m, (Ioc (x j) (x (j+1)) ∩ T).ncard) ≤
        (∑ j ∈ Finset.range m, (Ioc (x j) (x (j+1)) ∩ S).ncard) +
          ∑ j ∈ (Finset.range m).filter (fun j => j ∈ bad),
            (Icc (x j) (x (j+1)) ∩ T).ncard := by
    rw [Finset.sum_filter, ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hb : j ∈ bad
    · rw [if_pos hb]
      exact (ncard_le_ncard (inter_subset_inter_left _ Ioc_subset_Icc_self)
        (hT.subset inter_subset_right)).trans (Nat.le_add_left _ _)
    · rw [if_neg hb, Nat.add_zero]
      exact hgood j (Finset.mem_range.mp hj) hb
  rw [partition_ncard_initial hT (hx (Nat.zero_le m)),
    partition_ncard_initial hS (hx (Nat.zero_le m)),
    partition_ncard_Ioc hT x hx m, partition_ncard_Ioc hS x hx m]
  omega

theorem zero_ncard_partition_le_of_good_cells {f g : ℝ → ℝ}
    {x : ℕ → ℝ} (hx : Monotone x) (m : ℕ) (bad : Finset ℕ)
    (hF : {t | t ∈ Icc (x 0) (x m) ∧ f t = 0}.Finite)
    (hG : {t | t ∈ Icc (x 0) (x m) ∧ g t = 0}.Finite)
    (hgood : ∀ j < m, j ∉ bad →
      {t | t ∈ Ioc (x j) (x (j+1)) ∧ g t = 0}.ncard ≤
        {t | t ∈ Ioc (x j) (x (j+1)) ∧ f t = 0}.ncard) :
    {t | t ∈ Icc (x 0) (x m) ∧ g t = 0}.ncard ≤
      {t | t ∈ Icc (x 0) (x m) ∧ f t = 0}.ncard + 1 +
        ∑ j ∈ (Finset.range m).filter (fun j => j ∈ bad),
          {t | t ∈ Icc (x j) (x (j+1)) ∧ g t = 0}.ncard := by
  have hs (j : ℕ) (hj : j < m) : Icc (x j) (x (j+1)) ⊆ Icc (x 0) (x m) :=
    Icc_subset_Icc (hx (Nat.zero_le j)) (hx (Nat.succ_le_of_lt hj))
  have hIoc (u : ℝ → ℝ) (j : ℕ) (hj : j < m) :
      Ioc (x j) (x (j+1)) ∩ {t | t ∈ Icc (x 0) (x m) ∧ u t = 0} =
        {t | t ∈ Ioc (x j) (x (j+1)) ∧ u t = 0} := by
    ext t
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, hs j hj (Ioc_subset_Icc_self h.1), h.2⟩⟩
  have hIcc (u : ℝ → ℝ) (j : ℕ) (hj : j < m) :
      Icc (x j) (x (j+1)) ∩ {t | t ∈ Icc (x 0) (x m) ∧ u t = 0} =
        {t | t ∈ Icc (x j) (x (j+1)) ∧ u t = 0} := by
    ext t
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs j hj h.1, h.2⟩⟩
  have hp := ncard_partition_le_of_good_cells hF hG x hx m bad
    (fun j hj hb => by rw [hIoc g j hj, hIoc f j hj]; exact hgood j hj hb)
  have hWhole (u : ℝ → ℝ) :
      Icc (x 0) (x m) ∩ {t | t ∈ Icc (x 0) (x m) ∧ u t = 0} =
        {t | t ∈ Icc (x 0) (x m) ∧ u t = 0} :=
    inter_eq_right.mpr (fun _ ht => ht.1)
  rw [hWhole f, hWhole g] at hp
  refine hp.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun j hj => ?_)) _)
  rw [hIcc g j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)]

end KacFiniteMomentLimitSet
