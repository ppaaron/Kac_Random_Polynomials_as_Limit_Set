import KacLimitSet2611.KacOriginBandRootCover
import KacLimitSet2611.GaussianZeroSeriesBridge

set_option autoImplicit false

open Set Finset KacLimitSet2611
open scoped BigOperators Classical

namespace KacSecondMomentLimitSet

theorem realRootCount_sum_le_of_overlap {ι : Type*} (P : Polynomial ℝ)
    (B : Finset ι) (A : ι → Set ℝ) (U : Set ℝ) (m : ℕ)
    (hCover : ∀ i ∈ B, A i ⊆ U)
    (hOverlap : ∀ x : ℝ, (B.filter (fun i => x ∈ A i)).card ≤ m) :
    (∑ i ∈ B, realRootCount P (A i)) ≤ m * realRootCount P U := by
  classical
  simp only [realRootCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _hx
  by_cases hx : x ∈ U
  · rw [if_pos hx, mul_one]
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using hOverlap x
  · rw [if_neg hx, mul_zero]
    have hNone (i : ι) (hi : i ∈ B) : x ∉ A i := fun h => hx (hCover i hi h)
    simp only [Finset.sum_eq_zero (fun i hi => if_neg (hNone i hi)), le_refl]

theorem strict_mono_unit_cell_overlap {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (a : ℝ) (N : ℕ) (B : Finset (Fin N)) (x : ℝ) :
    (B.filter (fun i => x ∈ Icc (φ (a + (i.val : ℝ))) (φ (a + (i.val : ℝ) + 1)))).card ≤ 2 := by
  classical
  let S := B.filter (fun i => x ∈ Icc (φ (a + (i.val : ℝ))) (φ (a + (i.val : ℝ) + 1)))
  change S.card ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi, hMin⟩ := S.exists_min_image (fun i => i.val) hS
    have hSub : S.map Fin.valEmbedding ⊆ Finset.Icc i.val (i.val + 1) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      refine Finset.mem_Icc.mpr ⟨hMin k hk, ?_⟩
      have hkx := (Finset.mem_filter.mp hk).2
      have hix := (Finset.mem_filter.mp hi).2
      have hArg : a + (k.val : ℝ) ≤ a + (i.val : ℝ) + 1 := hφ.le_iff_le.mp (hkx.1.trans hix.2)
      have hNat : (k.val : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [hArg]
      exact_mod_cast hNat
    have hCard := Finset.card_le_card hSub
    simp only [Finset.card_map, Nat.card_Icc] at hCard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

theorem unit_tanh_cell_root_cover_le {ι : Type*} (P : Polynomial ℝ)
    (a : ℝ) (N : ℕ) (B : Finset (Fin N)) (S : Finset ι) (A : ι → Set ℝ)
    (hCover : ∀ i ∈ B,
      Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1)) ⊆ ⋃ j ∈ S, A j) :
    (∑ i ∈ B, realRootCount P (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1)))) ≤
      2 * ∑ j ∈ S, realRootCount P (A j) := by
  refine (realRootCount_sum_le_of_overlap P B _ _ 2 hCover (fun x => ?_)).trans ?_
  · have hh := strict_mono_unit_cell_overlap real_tanh_strictMono a N B x
    convert hh using 1
    congr 1
    ext i
    simp only [Finset.mem_filter]
  · exact Nat.mul_le_mul_left 2 (realRootCount_union_finset_le_sum P S A)

end KacSecondMomentLimitSet
