import KacLimitSet2611.KacOriginBandRootCover

set_option autoImplicit false

open Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem endpoint_dyadic_interval_cover (K : ℝ) (S : ℕ) :
    Icc (1 - (2 : ℝ) ^ S / K) 1 ⊆ Icc (1 - 1 / K) 1 ∪
      ⋃ s ∈ range S, Icc (1 - (2 : ℝ) ^ (s + 1) / K) (1 - (2 : ℝ) ^ s / K) := by
  induction S with
  | zero =>
    intro x hx
    exact Or.inl (by simpa only [pow_zero] using hx)
  | succ S hS =>
    intro x hx
    by_cases hPrev : 1 - (2 : ℝ) ^ S / K ≤ x
    · rcases hS ⟨hPrev, hx.2⟩ with hFirst | hRest
      · exact Or.inl hFirst
      · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hRest
        obtain ⟨hsMem, hxs⟩ := Set.mem_iUnion.mp hs
        exact Or.inr (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨
          Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hsMem)), hxs⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self S),
        ⟨hx.1, (lt_of_not_ge hPrev).le⟩⟩⟩)

theorem endpoint_dyadic_root_cover (P : Polynomial ℝ) (K : ℝ) (S : ℕ) :
    realRootCount P (Icc (1 - (2 : ℝ) ^ S / K) 1) ≤ realRootCount P (Icc (1 - 1 / K) 1) +
      ∑ s ∈ range S, realRootCount P (Icc (1 - (2 : ℝ) ^ (s + 1) / K) (1 - (2 : ℝ) ^ s / K)) := by
  exact (realRootCount_mono P (endpoint_dyadic_interval_cover K S)).trans
    ((realRootCount_union_le P _ _).trans (Nat.add_le_add le_rfl (realRootCount_union_finset_le_sum P _ _)))

theorem dyadic_endpoint_inverse_scale {b s : ℕ} (hs : s ≤ b) :
    1 / (2 : ℝ) ^ (b - s) = (2 : ℝ) ^ s / (2 : ℝ) ^ b := by
  have hPow : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - s) * (2 : ℝ) ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [hPow]
  field_simp

theorem dyadic_endpoint_double_inverse_scale {b s : ℕ} (hs : s ≤ b) :
    2 / (2 : ℝ) ^ (b - s) = (2 : ℝ) ^ (s + 1) / (2 : ℝ) ^ b := by
  calc
    _ = 2 * (1 / (2 : ℝ) ^ (b - s)) := by ring
    _ = _ := by rw [dyadic_endpoint_inverse_scale hs, pow_succ]; ring

theorem endpoint_dyadic_scale_root_cover (P : Polynomial ℝ) (b S : ℕ) (hS : S ≤ b) :
    realRootCount P (Icc (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1) ≤
      realRootCount P (Icc (1 - 1 / (2 : ℝ) ^ b) 1) +
        ∑ s ∈ range S, realRootCount P (Icc (1 - 2 / (2 : ℝ) ^ (b - s)) (1 - 1 / (2 : ℝ) ^ (b - s))) := by
  apply (endpoint_dyadic_root_cover P ((2 : ℝ) ^ b) S).trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have hsb : s ≤ b := (Finset.mem_range.mp hs).le.trans hS
  rw [dyadic_endpoint_inverse_scale hsb, dyadic_endpoint_double_inverse_scale hsb]

end KacSecondMomentLimitSet
