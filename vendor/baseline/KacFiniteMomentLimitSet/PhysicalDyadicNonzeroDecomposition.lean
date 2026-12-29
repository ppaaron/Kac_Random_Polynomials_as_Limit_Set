import KacFiniteMomentLimitSet.PhysicalDyadicDecomposition

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem sum_eq_sum_physicalDyadicBlocks_of_zero_not_mem {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (D : Finset ℕ) (hZero : 0 ∉ D) {N : ℕ}
    (hD : D ⊆ Finset.range (2 ^ N)) :
    (∑ i ∈ D, f i) = ∑ k ∈ Finset.range N, ∑ i ∈ D ∩ physicalDyadicBlock k, f i := by
  classical
  have hUnion := intersect_physicalDyadicBlock_union D hD
  have hErase : D.erase 0 = D := by
    ext i
    simp only [Finset.mem_erase]
    exact ⟨fun h => h.2, fun hi => ⟨fun h => hZero (h ▸ hi), hi⟩⟩
  rw [hErase] at hUnion
  calc
    _ = ∑ i ∈ (Finset.range N).biUnion (fun k => D ∩ physicalDyadicBlock k), f i := by rw [hUnion]
    _ = _ := by
      apply Finset.sum_biUnion
      intro k _ l _ hkl
      apply Finset.disjoint_left.mpr
      intro i hiK hiL
      exact (Finset.disjoint_left.mp (physicalDyadicBlock_disjoint k l hkl))
        (Finset.mem_inter.mp hiK).2 (Finset.mem_inter.mp hiL).2

end KacFiniteMomentLimitSet
