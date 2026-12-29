import KacFiniteMomentLimitSet.FilteredLocalRootTail
import KacFiniteMomentLimitSet.LocalRootThreshold

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Filter Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

def filteredCellCapEvent (N : ℕ) (P : ℝ[X]) (a : Fin N → ℝ) (L rH c₀ κ T : ℝ) : Set (ℕ → ℝ) :=
  {sample | ∃ i : Fin N, ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube (a i) (a i + L) rH) ∧
    (∀ z ∈ closedRealTube (a i) (a i + L) rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) ∧
    (¬ RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H) (a i) (a i + L) ∨
      (localRootThreshold T : ℝ) ≤
        (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) (a i) (a i + L) : ℝ))}

theorem filtered_gaussian_cell_cap_tail (k : ℕ) {rH : ℝ} (hrH : 0 < rH) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ ∀ κ c₀ G : ℝ, 3 / 4 < κ → 0 < c₀ → 0 < G → ∀ D : ℝ,
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ a : Fin N → ℝ, (∀ i, 2 ≤ a i) →
      gaussianCoefficientMeasure.real (filteredCellCapEvent N P a L rH c₀ κ T) ≤ Real.exp (-D * T) := by
  classical
  obtain ⟨L, c, d, B, hL, hL₁, hc, hd, hB, hLocal⟩ := filtered_gaussian_local_perturbation_count_tail k hrH
  refine ⟨L, hL, hL₁, ?_⟩
  intro κ c₀ G hκ hc₀ hG D
  filter_upwards [tendsto_localRootThreshold_atTop.eventually hLocal,
    eventually_localRootThreshold_error hκ hc₀ hc,
    eventually_localRootThreshold_union_budget hd hB hG D] with T hLocal hError hBudget
  intro N hN P hP hDegree a ha
  let E (i : Fin N) : Set (ℕ → ℝ) := filteredLocalPerturbationCountEvent P (a i) L rH c (localRootThreshold T)
  have hOne (i : Fin N) : gaussianCoefficientMeasure.real (E i) ≤
      B * Real.exp (-d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ))) :=
    hLocal P hP hDegree (a i) (ha i)
  have hSub : filteredCellCapEvent N P a L rH c₀ κ T ⊆ ⋃ i, E i := by
    rintro sample ⟨i, H, hH, hHBound, hAlternative⟩
    refine mem_iUnion.mpr ⟨i, H, hH, ?_, hAlternative⟩
    intro z hz
    exact (hHBound z hz).trans (Real.exp_le_exp.mpr (by linarith only [hError]))
  calc
    _ ≤ gaussianCoefficientMeasure.real (⋃ i, E i) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)
    _ ≤ ∑ i : Fin N, gaussianCoefficientMeasure.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : Fin N,
        B * Real.exp (-d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ))) := sum_le_sum (fun i _ => hOne i)
    _ = (N : ℝ) * (B * Real.exp (-d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ)))) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := hBudget N hN

theorem filtered_gaussian_cell_uniform_caps (k : ℕ) {rH : ℝ} (hrH : 0 < rH) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ ∀ κ c₀ G : ℝ, 3 / 4 < κ → 0 < c₀ → 0 < G → ∀ D : ℝ,
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ a : Fin N → ℝ, (∀ i, 2 ≤ a i) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ i : Fin N, ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube (a i) (a i + L) rH) →
          (∀ z ∈ closedRealTube (a i) (a i + L) rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H) (a i) (a i + L) ∧
            (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) (a i) (a i + L) : ℝ) <
              (localRootThreshold T : ℝ) := by
  classical
  obtain ⟨L, hL, hL₁, hTail⟩ := filtered_gaussian_cell_cap_tail k hrH
  refine ⟨L, hL, hL₁, ?_⟩
  intro κ c₀ G hκ hc₀ hG D
  filter_upwards [hTail κ c₀ G hκ hc₀ hG D] with T hTail
  intro N hN P hP hDegree a ha
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset gaussianCoefficientMeasure
    (filteredCellCapEvent N P a L rH c₀ κ T)
  refine ⟨E, hMeas, ?_, ?_⟩
  · change (gaussianCoefficientMeasure E).toReal ≤ _
    rw [hMeasure]
    exact hTail N hN P hP hDegree a ha
  · intro sample hGood i H hH hHBound
    have hNot : sample ∉ filteredCellCapEvent N P a L rH c₀ κ T := fun h => hGood (hSub h)
    constructor
    · by_contra h
      exact hNot ⟨i, H, hH, hHBound, Or.inl h⟩
    · apply lt_of_not_ge
      intro h
      exact hNot ⟨i, H, hH, hHBound, Or.inr h⟩

end KacFiniteMomentLimitSet
