import KacFiniteMomentLimitSet.FilteredCellSubfamilyTail

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Filter Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem filtered_gaussian_cell_subfamily_uniform_count (k : ℕ) {κ c₀ rH ε : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hrH : 0 < rH) (hε : 0 < ε) (D : ℝ) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ ∀ C G : ℝ, 0 < C → 0 < G →
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℝ, 2 ≤ a →
      (∀ i : Fin N, realIntervalCellLeft a L i.val ∈ Icc a b) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 2 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ S : Finset (Fin N), 0 < S.card → (S.card : ℝ) ≤ C * (1 + T ^ κ) →
        ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b rH) →
          (∀ z ∈ closedRealTube a b rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ i : Fin S.card, RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H)
            (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val)
            (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val + L)) ∧
          (∑ i : Fin S.card, (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H)
            (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val)
            (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val + L) : ℝ)) ≤ ε * T := by
  classical
  obtain ⟨L, hL, hL₁, hTail⟩ := filtered_gaussian_cell_subfamily_root_tail k hκ hκ₁ hc₀ hrH hε D
  refine ⟨L, hL, hL₁, ?_⟩
  intro C G hC hG
  filter_upwards [hTail C G hC hG] with T hTail
  intro N hN P hP hDegree a b ha hGrid
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset gaussianCoefficientMeasure
    (filteredCellSubfamilyRootEvent N P a b L rH c₀ κ ε C T)
  refine ⟨E, hMeas, ?_, ?_⟩
  · change (gaussianCoefficientMeasure E).toReal ≤ _
    rw [hMeasure]
    exact hTail N hN P hP hDegree a b ha hGrid
  · intro sample hGood S hs hSBound H hH hHBound
    have hNot : sample ∉ filteredCellSubfamilyRootEvent N P a b L rH c₀ κ ε C T :=
      fun h => hGood (hSub h)
    constructor
    · intro i
      by_contra hi
      exact hNot ⟨S, hs, hSBound, H, hH, hHBound, Or.inl ⟨i, hi⟩⟩
    · apply le_of_not_gt
      intro hCount
      exact hNot ⟨S, hs, hSBound, H, hH, hHBound, Or.inr hCount⟩

end KacFiniteMomentLimitSet
