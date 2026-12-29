import Mathlib

set_option autoImplicit false

/-! Dimension-independent geometric row sums for the rank argument in B.15. -/

open Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def indexGap (i j : ℕ) : ℕ := max i j - min i j

theorem indexGap_comm (i j : ℕ) : indexGap i j = indexGap j i := by
  simp only [indexGap, max_comm, min_comm]

theorem sum_geometric_positive_injective {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, 0 < f i)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑ i ∈ S, r ^ f i) ≤ r / (1 - r) := by
  let T := S.image (fun i => f i - 1)
  have he : (∑ k ∈ T, r ^ k) = ∑ i ∈ S, r ^ (f i - 1) := by
    unfold T
    apply Finset.sum_image
    intro i hi j hj hij
    apply hinj i hi j hj
    have hfi := hf i hi
    have hfj := hf j hj
    change f i - 1 = f j - 1 at hij
    omega
  have hs : (∑ i ∈ S, r ^ (f i - 1)) ≤ (1 - r)⁻¹ := by
    rw [← he, ← tsum_geometric_of_lt_one hr₀ hr₁]
    exact (summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum T
      (fun k _ => pow_nonneg hr₀ k)
  calc
    _ = r * ∑ i ∈ S, r ^ (f i - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← pow_succ']
      congr 1
      have hfi := hf i hi
      omega
    _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hs hr₀
    _ = _ := (div_eq_mul_inv _ _).symm

theorem geometric_off_diagonal_row_sum {n : ℕ} (i : Fin n)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑ j ∈ (Finset.univ.erase i), r ^ indexGap i.val j.val) ≤ 2 * r / (1 - r) := by
  let S := Finset.univ.erase i
  let L := S.filter (fun j => j < i)
  let U := S.filter (fun j => ¬j < i)
  have hL (j : Fin n) (hj : j ∈ L) : j.val < i.val := (Finset.mem_filter.mp hj).2
  have hU (j : Fin n) (hj : j ∈ U) : i.val < j.val := by
    have hnot : ¬j.val < i.val := (Finset.mem_filter.mp hj).2
    have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    have hval : j.val ≠ i.val := fun h => hne (Fin.ext h)
    omega
  have hLeft : (∑ j ∈ L, r ^ indexGap i.val j.val) ≤ r / (1 - r) := by
    have he : (∑ j ∈ L, r ^ indexGap i.val j.val) = ∑ j ∈ L, r ^ (i.val - j.val) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [indexGap, max_eq_left (hL j hj).le, min_eq_right (hL j hj).le]
    rw [he]
    apply sum_geometric_positive_injective L (fun j => i.val - j.val) _ _ hr₀ hr₁
    · intro j hj
      exact Nat.sub_pos_of_lt (hL j hj)
    · intro j hj k hk heq
      apply Fin.ext
      have hj' := hL j hj
      have hk' := hL k hk
      change i.val - j.val = i.val - k.val at heq
      omega
  have hRight : (∑ j ∈ U, r ^ indexGap i.val j.val) ≤ r / (1 - r) := by
    have he : (∑ j ∈ U, r ^ indexGap i.val j.val) = ∑ j ∈ U, r ^ (j.val - i.val) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [indexGap, max_eq_right (hU j hj).le, min_eq_left (hU j hj).le]
    rw [he]
    apply sum_geometric_positive_injective U (fun j => j.val - i.val) _ _ hr₀ hr₁
    · intro j hj
      exact Nat.sub_pos_of_lt (hU j hj)
    · intro j hj k hk heq
      apply Fin.ext
      have hj' := hU j hj
      have hk' := hU k hk
      change j.val - i.val = k.val - i.val at heq
      omega
  calc
    _ = (∑ j ∈ L, r ^ indexGap i.val j.val) + ∑ j ∈ U, r ^ indexGap i.val j.val :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => j < i) _).symm
    _ ≤ r / (1 - r) + r / (1 - r) := add_le_add hLeft hRight
    _ = _ := by ring

end KacFiniteMomentLimitSet
