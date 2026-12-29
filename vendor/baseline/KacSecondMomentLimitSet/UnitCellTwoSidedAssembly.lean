import KacSecondMomentLimitSet.UnitCellRootAssembly

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem unit_cell_two_sided_root_assembly (f g : ℝ → ℝ) (a : ℝ) (N : ℕ) (B : Finset (Fin N))
    (hF : {u | u ∈ Icc a (a + (N : ℝ)) ∧ f u = 0}.Finite)
    (hG : {u | u ∈ Icc a (a + (N : ℝ)) ∧ g u = 0}.Finite)
    (hCell : ∀ i ∉ B,
      {u | u ∈ Ioc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0}.ncard =
        {u | u ∈ Ioc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ g u = 0}.ncard) :
    |({u | u ∈ Icc a (a + (N : ℝ)) ∧ f u = 0}.ncard : ℝ) -
      ({u | u ∈ Icc a (a + (N : ℝ)) ∧ g u = 0}.ncard : ℝ)| ≤
        1 + (∑ i ∈ B, ({u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0}.ncard : ℝ)) +
          ∑ i ∈ B, ({u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ g u = 0}.ncard : ℝ) := by
  let x (j : ℕ) := a + (j : ℝ)
  have hx : Monotone x := fun i j hij => add_le_add le_rfl (Nat.cast_le.mpr hij)
  have hForward := zero_ncard_fin_partition_le_two_bad_sets hx N 0 B ∅
    (by simpa only [x, Nat.cast_zero, add_zero] using hG)
    (by simpa only [x, Nat.cast_zero, add_zero] using hF)
    (fun i hi _ => by simpa only [x, Nat.cast_add, Nat.cast_one, add_assoc] using (hCell i hi).le)
    (fun _ _ h => False.elim (Finset.notMem_empty _ h))
  have hBackward := zero_ncard_fin_partition_le_two_bad_sets hx N 0 B ∅
    (by simpa only [x, Nat.cast_zero, add_zero] using hF)
    (by simpa only [x, Nat.cast_zero, add_zero] using hG)
    (fun i hi _ => by simpa only [x, Nat.cast_add, Nat.cast_one, add_assoc] using (hCell i hi).ge)
    (fun _ _ h => False.elim (Finset.notMem_empty _ h))
  simp only [x, Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, add_assoc,
    Finset.card_empty, Nat.mul_zero] at hForward hBackward
  have hFReal : ({u | u ∈ Icc a (a + (N : ℝ)) ∧ f u = 0}.ncard : ℝ) ≤
      ({u | u ∈ Icc a (a + (N : ℝ)) ∧ g u = 0}.ncard : ℝ) + 1 +
        ∑ i ∈ B, ({u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0}.ncard : ℝ) := by
    have hh := Nat.cast_le (α := ℝ).mpr hForward
    push_cast at hh
    simpa only [add_assoc, Nat.cast_add, Nat.cast_one] using hh
  have hGReal : ({u | u ∈ Icc a (a + (N : ℝ)) ∧ g u = 0}.ncard : ℝ) ≤
      ({u | u ∈ Icc a (a + (N : ℝ)) ∧ f u = 0}.ncard : ℝ) + 1 +
        ∑ i ∈ B, ({u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ g u = 0}.ncard : ℝ) := by
    have hh := Nat.cast_le (α := ℝ).mpr hBackward
    push_cast at hh
    simpa only [add_assoc, Nat.cast_add, Nat.cast_one] using hh
  have hFSum : 0 ≤ ∑ i ∈ B, ({u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ f u = 0}.ncard : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hGSum : 0 ≤ ∑ i ∈ B, ({u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ g u = 0}.ncard : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith only [hGReal, hFSum], by linarith only [hFReal, hGSum]⟩

end KacSecondMomentLimitSet
