import KacFiniteMomentLimitSet.PhysicalDyadicBlocks

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem physicalDyadicBlock_union (N : ℕ) :
    (Finset.range N).biUnion physicalDyadicBlock = Finset.Ico 1 (2 ^ N) := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext i
    simp only [physicalDyadicBlock, Finset.mem_union, Finset.mem_Ico]
    have hPow : 1 ≤ 2 ^ N := Nat.succ_le_of_lt (pow_pos (by norm_num : (0 : ℕ) < 2) N)
    have hGrow : 2 ^ N ≤ 2 ^ (N + 1) := by rw [pow_succ]; omega
    omega

theorem intersect_physicalDyadicBlock_union (D : Finset ℕ) {N : ℕ}
    (hD : D ⊆ Finset.range (2 ^ N)) :
    (Finset.range N).biUnion (fun k => D ∩ physicalDyadicBlock k) = D.erase 0 := by
  classical
  ext i
  have hCover : (∃ k ∈ Finset.range N, i ∈ physicalDyadicBlock k) ↔ 1 ≤ i ∧ i < 2 ^ N := by
    rw [← Finset.mem_biUnion, physicalDyadicBlock_union, Finset.mem_Ico]
  simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨k, hk, hiD, hiK⟩
    have h := hCover.mp ⟨k, hk, hiK⟩
    exact ⟨by omega, hiD⟩
  · rintro ⟨hiZero, hiD⟩
    have hiBound := Finset.mem_range.mp (hD hiD)
    obtain ⟨k, hk, hiK⟩ := hCover.mpr ⟨by omega, hiBound⟩
    exact ⟨k, hk, hiD, hiK⟩

theorem sum_eq_sum_physicalDyadicBlocks {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (hf : f 0 = 0) (D : Finset ℕ) {N : ℕ}
    (hD : D ⊆ Finset.range (2 ^ N)) :
    (∑ i ∈ D, f i) = ∑ k ∈ Finset.range N, ∑ i ∈ D ∩ physicalDyadicBlock k, f i := by
  classical
  have hErase : (∑ i ∈ D.erase 0, f i) = ∑ i ∈ D, f i := by
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro i hiD hiErase
    have hi : i = 0 := by
      by_contra h
      exact hiErase (Finset.mem_erase.mpr ⟨h, hiD⟩)
    simpa only [hi] using hf
  rw [← hErase, ← intersect_physicalDyadicBlock_union D hD]
  apply Finset.sum_biUnion
  intro k _ l _ hkl
  apply Finset.disjoint_left.mpr
  intro i hiK hiL
  exact (Finset.disjoint_left.mp (physicalDyadicBlock_disjoint k l hkl))
    (Finset.mem_inter.mp hiK).2 (Finset.mem_inter.mp hiL).2

end KacFiniteMomentLimitSet
