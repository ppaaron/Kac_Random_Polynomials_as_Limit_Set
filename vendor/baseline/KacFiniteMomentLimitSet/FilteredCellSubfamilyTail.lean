import KacFiniteMomentLimitSet.FilteredAllSubgridLogTail
import KacFiniteMomentLimitSet.FilteredLinearCellSampling
import KacFiniteMomentLimitSet.PerturbedCellFamilyBound
import KacFiniteMomentLimitSet.PerturbationCellGeometry

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Filter Finset Set Metric Complex
open scoped Topology

namespace KacFiniteMomentLimitSet

def filteredCellSubfamilyRootEvent (N : ℕ) (P : ℝ[X]) (a b L rH c₀ κ ε C T : ℝ) : Set (ℕ → ℝ) :=
  {sample | ∃ S : Finset (Fin N), 0 < S.card ∧ (S.card : ℝ) ≤ C * (1 + T ^ κ) ∧
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b rH) ∧
      (∀ z ∈ closedRealTube a b rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) ∧
      ((∃ i : Fin S.card, ¬ RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H)
        (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val)
        (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val + L)) ∨
      ε * T < ∑ i : Fin S.card, (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H)
        (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val)
        (realIntervalCellLeft a L (S.orderEmbOfFin rfl i).val + L) : ℝ))}

theorem filtered_gaussian_cell_subfamily_root_tail (k : ℕ) {κ c₀ rH ε : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hrH : 0 < rH) (hε : 0 < ε) (D : ℝ) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ ∀ C G : ℝ, 0 < C → 0 < G →
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℝ, 2 ≤ a →
      (∀ i : Fin N, realIntervalCellLeft a L i.val ∈ Icc a b) →
      gaussianCoefficientMeasure.real (filteredCellSubfamilyRootEvent N P a b L rH c₀ κ ε C T) ≤
        2 * Real.exp (-D * T) := by
  classical
  obtain ⟨rG, M, hrG, _, hM, hEnvelope⟩ := filteredGaussianComplexProcess_uniform_envelope k
  obtain ⟨rA, hrA, _, hAnalytic⟩ := filteredGaussianComplexProcess_uniform_analytic k
  obtain ⟨R, L, _, hL, hL₁, hRadius, hRG, hRA, hRH, hCost⟩ :=
    perturbation_cell_geometry hrG hrA hrH hε (D + 1)
  refine ⟨L, hL, hL₁, ?_⟩
  intro C G hC hG
  obtain ⟨A, hA, hSmall⟩ := filtered_linear_cell_sampling_tail k hκ hκ₁ hc₀ hG hL hL₁ (D + 1)
  have hLog := filteredGaussian_all_small_subgrid_log_tail k (by linarith only [hκ] : 0 < κ)
    hκ₁ hC hG hM.le hL hL₁ (D + 1)
  filter_upwards [hSmall, hLog, eventually_ge_atTop (1 : ℝ)] with T hSmall hLog hT
  intro N hN P hP hDegree a b ha hGrid
  let left (i : Fin N) : ℝ := realIntervalCellLeft a L i.val
  have hLeft₂ (i : Fin N) : 2 ≤ left i := ha.trans (hGrid i).1
  let s : ℕ := shortCellSampleNumber A κ T
  have hs : 0 < s := (shortCellSampleNumber_bounds (zero_lt_one.trans_le hA) hκ₁.le hT).1
  let u₀ : ℝ := a + L / ((s : ℝ) + 1)
  have hu₀ : 2 ≤ u₀ := ha.trans (le_add_of_nonneg_right (by positivity))
  let f (i : Fin N) (sample : ℕ → ℝ) : ℝ := filteredComplexCircleEnvelope P (left i) rG sample
  have hf (i : Fin N) (sample : ℕ → ℝ) : 0 ≤ f i sample :=
    filteredComplexCircleEnvelope_nonnegative P (left i) rG sample
  have hMoment (i : Fin N) (n : ℕ) :
      Integrable (fun sample => f i sample ^ n) gaussianCoefficientMeasure ∧
      (∫ sample, f i sample ^ n ∂gaussianCoefficientMeasure) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ) :=
    (hEnvelope P hP hDegree (left i) (hLeft₂ i)).2 n
  let small : Set (ℕ → ℝ) := {sample | ∃ i : Fin N, ∀ j : Fin s,
    |filteredGaussianProcess P (gaussianShortCellGrid (left i) L s j) sample| ≤ 2 * Real.exp (-c₀ * T ^ κ)}
  let large : Set (ℕ → ℝ) := {sample | ∃ S : Finset (Fin N), 0 < S.card ∧
    (S.card : ℝ) ≤ C * (1 + T ^ κ) ∧ 8 * ((D + 1) + 2) * T ≤ selectedGridLogCost P u₀ L f S sample}
  have hSmallProb : gaussianCoefficientMeasure.real small ≤ Real.exp (-(D + 1) * T) :=
    hSmall N hN P hP hDegree left hLeft₂
  have hLargeProb : gaussianCoefficientMeasure.real large ≤ Real.exp (-(D + 1) * T) :=
    hLog N hN P hP hDegree u₀ hu₀ f hf hMoment
  have hEnvelopeAll : ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ i : Fin N, ∀ z : ℂ,
      ‖z - (left i : ℂ)‖ ≤ rG / 2 → ‖filteredGaussianComplexProcess P sample z‖ ≤ f i sample :=
    ae_all_iff.mpr (fun i => (hEnvelope P hP hDegree (left i) (hLeft₂ i)).1)
  have hNonzeroAll : ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ i : Fin N,
      filteredGaussianProcess P (u₀ + L * (i.val : ℝ)) sample ≠ 0 :=
    ae_all_iff.mpr (fun i => filteredGaussianProcess_ne_zero_ae hP
      (hu₀.trans (le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _)))))
  have hSub : filteredCellSubfamilyRootEvent N P a b L rH c₀ κ ε C T ≤ᵐ[gaussianCoefficientMeasure]
      (small ∪ large : Set (ℕ → ℝ)) := by
    filter_upwards [hAnalytic, hEnvelopeAll, hNonzeroAll] with sample hAnalytic hEnvelopeAll hNonzeroAll
    intro hBad
    by_cases hSmallEvent : sample ∈ small
    · exact Or.inl hSmallEvent
    · apply Or.inr
      obtain ⟨S, hsS, hSBound, H, hH, hHBound, hAlternative⟩ := hBad
      let e : Fin S.card → Fin N := S.orderEmbOfFin rfl
      have hCell (i : Fin S.card) : ∃ j : Fin s,
          2 * Real.exp (-c₀ * T ^ κ) <
            ‖filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left (e i)) L s j : ℂ)‖ := by
        have hNot : ¬ ∀ j : Fin s,
            |filteredGaussianProcess P (gaussianShortCellGrid (left (e i)) L s j) sample| ≤
              2 * Real.exp (-c₀ * T ^ κ) := fun h => hSmallEvent ⟨e i, h⟩
        push Not at hNot
        simpa only [filteredGaussianComplexProcess_ofReal, Complex.norm_real, Real.norm_eq_abs] using hNot
      have hFirstNorm (i : Fin S.card) :
          ‖filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left (e i)) L s ⟨0, hs⟩ : ℂ)‖ =
            |filteredGaussianProcess P (u₀ + L * ((e i).val : ℝ)) sample| := by
        rw [filteredGaussianComplexProcess_ofReal, Complex.norm_real, Real.norm_eq_abs]
        rw [realIntervalCell_grid_first a L (e i).val hs]
      have hFirst (i : Fin S.card) :
          filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left (e i)) L s ⟨0, hs⟩ : ℂ) ≠ 0 := by
        apply norm_pos_iff.mp
        rw [hFirstNorm]
        exact abs_pos.mpr (hNonzeroAll (e i))
      have hδ : Real.exp (-c₀ * T ^ κ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le)
          (Real.rpow_nonneg (zero_le_one.trans hT) κ))
      have hResult := perturbed_cell_family_log_bound hL hs hRadius hRG hRA hRH hδ
        (fun i => left (e i)) (fun i => hGrid (e i)) (fun i => f (e i) sample) (fun i => hf (e i) sample)
        (fun i z hz => hAnalytic P hP hDegree (left (e i)) (hLeft₂ (e i)) z hz)
        (fun i => hEnvelopeAll (e i)) hH hHBound hCell hFirst
      have hCount := hAlternative.resolve_left (by rintro ⟨i, hi⟩; exact hi (hResult.1 i))
      have hBound : (∑ i : Fin S.card, (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H)
          (left (e i)) (left (e i) + L) : ℝ)) ≤ selectedGridLogCost P u₀ L f S sample / Real.log (R / (2 * L)) := by
        have h := hResult.2
        change (∑ i : Fin S.card, (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H)
            (left (e i)) (left (e i) + L) : ℝ)) ≤
          (∑ i : Fin S.card, Real.log (2 * (1 + f (e i) sample) /
            ‖filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left (e i)) L s ⟨0, hs⟩ : ℂ)‖)) /
              Real.log (R / (2 * L)) at h
        simpa only [hFirstNorm] using h
      have hLogPos : 0 < Real.log (R / (2 * L)) :=
        Real.log_pos ((one_lt_div (mul_pos (by norm_num) hL)).mpr hRadius)
      have hCostLarge := (lt_div_iff₀ hLogPos).mp (hCount.trans_le hBound)
      refine ⟨S, hsS, hSBound, ?_⟩
      have hThreshold := mul_le_mul_of_nonneg_right hCost (zero_le_one.trans hT)
      exact hThreshold.trans (by nlinarith only [hCostLarge])
  calc
    _ ≤ gaussianCoefficientMeasure.real (small ∪ large) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    _ ≤ gaussianCoefficientMeasure.real small + gaussianCoefficientMeasure.real large := measureReal_union_le small large
    _ ≤ Real.exp (-(D + 1) * T) + Real.exp (-(D + 1) * T) := add_le_add hSmallProb hLargeProb
    _ = 2 * Real.exp (-(D + 1) * T) := by ring
    _ ≤ 2 * Real.exp (-D * T) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hT])) (by norm_num)

end KacFiniteMomentLimitSet
