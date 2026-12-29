import KacFiniteMomentLimitSet.CompactBandComponents

set_option autoImplicit false

open Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem compact_component_interval_cell_cover {G : Set ℝ}
    (hCompact : IsCompact G) (hFinite : (connectedComponentsOfSet G).Finite) :
    ∃ S : Finset (Set ℝ), S.card = (connectedComponentsOfSet G).ncard ∧
      (∀ J ∈ S, sInf J ≤ sSup J ∧ J = Icc (sInf J) (sSup J) ∧ J ⊆ G) ∧
      ∀ c e : ℝ, c ≤ e → Icc c e ⊆ G → ∃ J ∈ S, Icc c e ⊆ J := by
  classical
  let S := hFinite.toFinset
  refine ⟨S, (Set.ncard_eq_toFinset_card _ hFinite).symm, ?_, ?_⟩
  · intro J hJ
    obtain ⟨x, hx, rfl⟩ := hFinite.mem_toFinset.mp hJ
    have hMin := compact_component_minimum hCompact hx
    have hMax := compact_component_maximum hCompact hx
    exact ⟨hMin.2 hMax.1, compact_component_eq_Icc hCompact hx, connectedComponentIn_subset G x⟩
  · intro c e hce hSub
    have hc : c ∈ G := hSub ⟨le_rfl, hce⟩
    refine ⟨connectedComponentIn G c, hFinite.mem_toFinset.mpr ⟨c, hc, rfl⟩, ?_⟩
    exact (Real.convex_iff_isPreconnected.mp (convex_Icc c e)).subset_connectedComponentIn
      ⟨le_rfl, hce⟩ hSub

end KacSecondMomentLimitSet
