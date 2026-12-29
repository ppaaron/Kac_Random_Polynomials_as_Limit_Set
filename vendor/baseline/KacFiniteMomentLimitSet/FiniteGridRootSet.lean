import KacFiniteMomentLimitSet.FiniteIntervalRootCover

set_option autoImplicit false

open Set

namespace KacFiniteMomentLimitSet

theorem finite_grid_root_set {f : ℝ → ℝ} {a L : ℝ} (hL : 0 < L) (N : ℕ)
    (hCells : ∀ i : Fin N, {u | u ∈ Icc (realIntervalCellLeft a L i.val)
      (realIntervalCellLeft a L i.val + L) ∧ f u = 0}.Finite) :
    {u | u ∈ Icc a (a + L * (N : ℝ)) ∧ f u = 0}.Finite := by
  by_cases hN : 0 < N
  · exact (finite_root_cover_count (fun i : Fin N => realIntervalCellLeft a L i.val)
      (fun i => realIntervalCellLeft a L i.val + L)
      (fun _ hu => equally_spaced_intervals_cover hL hN hu) hCells).1
  · have hNZero : N = 0 := by omega
    subst N
    apply (Set.finite_singleton a).subset
    rintro u ⟨hu, _⟩
    have hu' : a ≤ u ∧ u ≤ a := by simpa only [Nat.cast_zero, mul_zero, add_zero, Set.mem_Icc] using hu
    exact le_antisymm hu'.2 hu'.1

end KacFiniteMomentLimitSet
