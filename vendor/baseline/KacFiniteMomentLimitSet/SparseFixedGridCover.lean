import KacFiniteMomentLimitSet.GridIntervalPacking
import KacFiniteMomentLimitSet.SparseTransitionSet

set_option autoImplicit false

open Set Finset

namespace KacFiniteMomentLimitSet

theorem continuous_interval_avoids_band {f : ℝ → ℝ} {a b l h : ℝ} (hab : a ≤ b)
    (hlh : l ≤ h) (hf : ContinuousOn f (Icc a b))
    (hAvoid : ∀ t ∈ Icc a b, ¬ (l ≤ f t ∧ f t ≤ h)) :
    (∀ t ∈ Icc a b, f t < l) ∨ (∀ t ∈ Icc a b, h < f t) := by
  by_cases ha : f a < l
  · left
    intro t ht
    apply lt_of_not_ge
    intro ht'
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc ht.1
      (hf.mono (Icc_subset_Icc le_rfl ht.2)) ⟨ha.le, ht'⟩
    exact hAvoid v ⟨hv.1, hv.2.trans ht.2⟩ (by rw [he]; exact ⟨le_rfl, hlh⟩)
  · right
    have hfa : h < f a := lt_of_not_ge (fun hh => hAvoid a ⟨le_rfl, hab⟩ ⟨le_of_not_gt ha, hh⟩)
    intro t ht
    apply lt_of_not_ge
    intro ht'
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc' ht.1
      (hf.mono (Icc_subset_Icc le_rfl ht.2)) ⟨ht', hfa.le⟩
    exact hAvoid v ⟨hv.1, hv.2.trans ht.2⟩ (by rw [he]; exact ⟨hlh, le_rfl⟩)

theorem sparse_transition_fixed_grid_cover {k N : ℕ} (hk : 0 < k)
    (c : Fin k → ℝ) (n : Fin k → ℕ) {a L r d : ℝ}
    (ha : 2 ≤ a) (hL : 0 < L) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∃ B : Finset (Fin N),
      (B.card : ℝ) ≤ (4 * (k : ℝ) ^ 2 + 1) *
        ((128 * (k : ℝ) * (1 + r) + 2 * d) / L + 2) ∧
      ∀ i : Fin N, i ∉ B →
        (∀ t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L + d),
          |sparseTanhProfile c n t| < Real.exp (-r)) ∨
        (∀ t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L + d),
          Real.exp r < |sparseTanhProfile c n t|) := by
  classical
  obtain ⟨S, hCard, hCover, hIntervals⟩ := sparse_transition_interval_cover hk c n hr
  let B := gridCellsNearIntervals N a L d S
  refine ⟨B, ?_, ?_⟩
  · have hS : ∀ p ∈ S, p.1 ≤ p.2 ∧ p.2 - p.1 ≤ 128 * (k : ℝ) * (1 + r) :=
      fun p hp => ⟨(hIntervals p hp).2.1, (hIntervals p hp).2.2.1⟩
    have hBound := gridCellsNearIntervals_card_le (N := N) (a := a) hL hd S hS
    have hCardReal : (S.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 + 1 := by exact_mod_cast hCard
    apply hBound.trans
    apply mul_le_mul_of_nonneg_right hCardReal
    positivity
  · intro i hi
    let u := realIntervalCellLeft a L i.val
    have hu : 2 ≤ u := by
      dsimp only [u, realIntervalCellLeft]
      exact ha.trans (le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _)))
    have hAvoid : ∀ t ∈ Icc u (u + L + d),
        ¬ (Real.exp (-r) ≤ |sparseTanhProfile c n t| ∧ |sparseTanhProfile c n t| ≤ Real.exp r) := by
      intro t ht hBand
      have htBand : t ∈ sparseTransitionBand c n r := ⟨by linarith only [hu, ht.1], hBand⟩
      obtain ⟨p, hp, htp⟩ := (hCover t).mp htBand
      apply hi
      exact mem_gridCellsNearIntervals.mpr ⟨p, hp,
        by change u ≤ p.2 + d; linarith only [ht.1, htp.2, hd],
        by change p.1 - d ≤ u + L; linarith only [ht.2, htp.1]⟩
    exact continuous_interval_avoids_band (by linarith only [hL, hd])
      (Real.exp_le_exp.mpr (by linarith only [hr]))
      (sparseTanhProfile_continuous c n).abs.continuousOn hAvoid

end KacFiniteMomentLimitSet
