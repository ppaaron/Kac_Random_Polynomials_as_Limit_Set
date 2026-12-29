import KacFiniteMomentLimitSet.TwoBadPartitionRootCount

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem unit_cell_root_count_assembly (f g : ℝ → ℝ) (a : ℝ) (N : ℕ) (B : Finset (Fin N))
    (hF : {u | u ∈ Icc a (a + (N : ℝ)) ∧ f u = 0}.Finite)
    (hG : {u | u ∈ Icc a (a + (N : ℝ)) ∧ g u = 0}.Finite)
    (hEndpoint : ∀ i : Fin N, g (a + (i.val : ℝ)) ≠ 0)
    (hCell : ∀ i ∉ B,
      {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0}.ncard ≤
        {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ g u = 0}.ncard) :
    {u | u ∈ Icc a (a + (N : ℝ)) ∧ f u = 0}.ncard ≤
      {u | u ∈ Icc a (a + (N : ℝ)) ∧ g u = 0}.ncard + 1 +
        ∑ i ∈ B, {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0}.ncard := by
  classical
  let x (j : ℕ) := a + (j : ℝ)
  have hx : Monotone x := by
    intro i j hij
    change a + (i : ℝ) ≤ a + (j : ℝ)
    exact add_le_add le_rfl (Nat.cast_le.mpr hij)
  have hGood (i : Fin N) (hi : i ∉ B) (_hEmpty : i ∉ (∅ : Finset (Fin N))) :
      {u | u ∈ Ioc (x i.val) (x (i.val + 1)) ∧ f u = 0}.ncard ≤
        {u | u ∈ Ioc (x i.val) (x (i.val + 1)) ∧ g u = 0}.ncard := by
    have hInside : Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ⊆ Icc a (a + (N : ℝ)) := by
      intro u hu
      have hIndex : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      exact ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hu.1, by linarith only [hu.2, hIndex]⟩
    have hFcell : {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0}.Finite :=
      hF.subset (fun _ hu => ⟨hInside hu.1, hu.2⟩)
    have hIocF := Set.ncard_le_ncard (show
      {u | u ∈ Ioc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0} ⊆
        {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0} from
          fun _ hu => ⟨Ioc_subset_Icc_self hu.1, hu.2⟩) hFcell
    have hGset : {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ g u = 0} =
        {u | u ∈ Ioc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ g u = 0} := by
      ext u
      constructor
      · rintro ⟨hu, hZero⟩
        refine ⟨⟨lt_of_le_of_ne hu.1 ?_, hu.2⟩, hZero⟩
        intro he
        exact hEndpoint i (he.symm ▸ hZero)
      · exact fun hu => ⟨Ioc_subset_Icc_self hu.1, hu.2⟩
    have hh := hIocF.trans (hCell i hi)
    rw [hGset] at hh
    simpa only [x, Nat.cast_add, Nat.cast_one, add_assoc] using hh
  have hh := zero_ncard_fin_partition_le_two_bad_sets hx N 0 B ∅
    (by simpa only [x, Nat.cast_zero, add_zero] using hG)
    (by simpa only [x, Nat.cast_zero, add_zero] using hF) hGood
    (fun _ _ h => False.elim (Finset.notMem_empty _ h))
  simpa only [x, Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, add_assoc,
    Finset.card_empty, Nat.mul_zero] using hh

end KacSecondMomentLimitSet
