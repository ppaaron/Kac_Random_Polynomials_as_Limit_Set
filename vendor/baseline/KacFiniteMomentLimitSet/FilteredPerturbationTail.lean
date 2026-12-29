import KacFiniteMomentLimitSet.FilteredLogRatioTail
import KacFiniteMomentLimitSet.PerturbedIntervalCellBound
import KacFiniteMomentLimitSet.PerturbedCellRegularity
import KacFiniteMomentLimitSet.PerturbationCellGeometry
import KacFiniteMomentLimitSet.FilteredShortCellSampling
import KacFiniteMomentLimitSet.FilteredAnalyticEnvelope

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Filter Finset Set Metric Complex
open scoped Topology

namespace KacFiniteMomentLimitSet

def filteredPerturbationRootEvent (P : ℝ[X]) (a b rH c₀ κ ε T : ℝ) : Set (ℕ → ℝ) :=
  {sample | ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b rH) ∧
    (∀ z ∈ closedRealTube a b rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) ∧
    (¬ RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H) a b ∨
      ε * T < (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) a b : ℝ))}

theorem filtered_gaussian_perturbation_root_tail (k : ℕ) {κ c₀ C₀ rH ε : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hrH : 0 < rH) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b → b - a ≤ C₀ * (1 + T ^ κ) →
      gaussianCoefficientMeasure.real (filteredPerturbationRootEvent P a b rH c₀ κ ε T) ≤
        2 * Real.exp (-D * T) := by
  classical
  obtain ⟨rG, M, hrG, _, hM, hEnvelope⟩ := filteredGaussianComplexProcess_uniform_envelope k
  obtain ⟨rA, hrA, _, hAnalytic⟩ := filteredGaussianComplexProcess_uniform_analytic k
  obtain ⟨R, L, hR, hL, hL₁, hRadius, hRG, hRA, hRH, hCost⟩ :=
    perturbation_cell_geometry hrG hrA hrH hε D
  let C : ℝ := C₀ / L + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨A, hA, hSmall⟩ := filtered_short_cell_sampling_tail k hκ hκ₁ hc₀ hC hL hL₁ (D + 1)
  have hLog := filteredGaussian_grid_log_ratio_tail k (by linarith only [hκ] : 0 < κ)
    hκ₁ hC hM.le hL hL₁ (D + 1)
  filter_upwards [hSmall, hLog, eventually_ge_atTop (1 : ℝ)] with T hSmall hLog hT
  intro P hP hDegree a b ha hab hLength
  let m : ℕ := realIntervalCellCount a b L
  have hm : 0 < m := realIntervalCellCount_positive a b L
  have hmBound : (m : ℝ) ≤ C * (1 + T ^ κ) :=
    realIntervalCellCount_scaled_upper hab hL (Real.rpow_nonneg (zero_le_one.trans hT) κ) hLength
  let left (i : Fin m) : ℝ := realIntervalCellLeft a L i.val
  have hLeft (i : Fin m) : left i ∈ Icc a b := realIntervalCellLeft_mem hab hL i
  have hLeft₂ (i : Fin m) : 2 ≤ left i := ha.trans (hLeft i).1
  let s : ℕ := shortCellSampleNumber A κ T
  have hs : 0 < s := (shortCellSampleNumber_bounds (zero_lt_one.trans_le hA) hκ₁.le hT).1
  let u₀ : ℝ := a + L / ((s : ℝ) + 1)
  have hu₀ : 2 ≤ u₀ := ha.trans (le_add_of_nonneg_right (by positivity))
  let f (i : Fin m) (sample : ℕ → ℝ) : ℝ := filteredComplexCircleEnvelope P (left i) rG sample
  have hf (i : Fin m) (sample : ℕ → ℝ) : 0 ≤ f i sample :=
    filteredComplexCircleEnvelope_nonnegative P (left i) rG sample
  have hMoment (i : Fin m) (n : ℕ) :
      Integrable (fun sample => f i sample ^ n) gaussianCoefficientMeasure ∧
      (∫ sample, f i sample ^ n ∂gaussianCoefficientMeasure) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ) :=
    (hEnvelope P hP hDegree (left i) (hLeft₂ i)).2 n
  let small : Set (ℕ → ℝ) := {sample | ∃ i : Fin m, ∀ j : Fin s,
    |filteredGaussianProcess P (gaussianShortCellGrid (left i) L s j) sample| ≤ 2 * Real.exp (-c₀ * T ^ κ)}
  let cost (sample : ℕ → ℝ) : ℝ := ∑ i : Fin m,
    Real.log (2 * (1 + f i sample) / |filteredGaussianProcess P (u₀ + L * (i.val : ℝ)) sample|)
  let large : Set (ℕ → ℝ) := {sample | 8 * (D + 2) * T ≤ cost sample}
  have hSmallProb : gaussianCoefficientMeasure.real small ≤ Real.exp (-(D + 1) * T) :=
    hSmall m hmBound (fun _ => P) (fun _ => hP) (fun _ => hDegree) left hLeft₂
  have hLargeProb : gaussianCoefficientMeasure.real large ≤ Real.exp (-(D + 1) * T) := by
    simpa only [add_assoc, one_add_one_eq_two] using
      hLog m hm hmBound (fun _ => P) (fun _ => hP) (fun _ => hDegree) u₀ hu₀ f hf hMoment
  have hEnvelopeAll : ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ i : Fin m, ∀ z : ℂ,
      ‖z - (left i : ℂ)‖ ≤ rG / 2 → ‖filteredGaussianComplexProcess P sample z‖ ≤ f i sample :=
    ae_all_iff.mpr (fun i => (hEnvelope P hP hDegree (left i) (hLeft₂ i)).1)
  have hNonzeroAll : ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ i : Fin m,
      filteredGaussianProcess P (u₀ + L * (i.val : ℝ)) sample ≠ 0 :=
    ae_all_iff.mpr (fun i => filteredGaussianProcess_ne_zero_ae hP
      (hu₀.trans (le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _)))))
  have hSub : filteredPerturbationRootEvent P a b rH c₀ κ ε T ≤ᵐ[gaussianCoefficientMeasure]
      (small ∪ large : Set (ℕ → ℝ)) := by
    filter_upwards [hAnalytic, hEnvelopeAll, hNonzeroAll] with sample hAnalytic hEnvelopeAll hNonzeroAll
    intro hBad
    by_cases hSmallEvent : sample ∈ small
    · exact Or.inl hSmallEvent
    · apply Or.inr
      obtain ⟨H, hH, hHBound, hAlternative⟩ := hBad
      have hCell (i : Fin m) : ∃ j : Fin s,
          2 * Real.exp (-c₀ * T ^ κ) <
            ‖filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left i) L s j : ℂ)‖ := by
        have hNot : ¬ ∀ j : Fin s,
            |filteredGaussianProcess P (gaussianShortCellGrid (left i) L s j) sample| ≤
              2 * Real.exp (-c₀ * T ^ κ) := fun h => hSmallEvent ⟨i, h⟩
        push Not at hNot
        simpa only [filteredGaussianComplexProcess_ofReal, Complex.norm_real, Real.norm_eq_abs] using hNot
      have hRegular := perturbed_interval_cell_regularity hab hL hRadius hRA hRH
        (Real.exp_pos (-c₀ * T ^ κ)).le
        (fun i z hz => hAnalytic P hP hDegree (left i) (hLeft₂ i) z hz)
        hH hHBound hCell
      have hCount := hAlternative.resolve_left (not_not.mpr hRegular)
      have hFirstNorm (i : Fin m) :
          ‖filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left i) L s ⟨0, hs⟩ : ℂ)‖ =
            |filteredGaussianProcess P (u₀ + L * (i.val : ℝ)) sample| := by
        rw [filteredGaussianComplexProcess_ofReal, Complex.norm_real, Real.norm_eq_abs]
        rw [realIntervalCell_grid_first a L i.val hs]
      have hFirst (i : Fin m) :
          filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left i) L s ⟨0, hs⟩ : ℂ) ≠ 0 := by
        apply norm_pos_iff.mp
        rw [hFirstNorm]
        exact abs_pos.mpr (hNonzeroAll i)
      have hδ : Real.exp (-c₀ * T ^ κ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le)
          (Real.rpow_nonneg (zero_le_one.trans hT) κ))
      have hBound := perturbed_interval_cell_log_bound hab hL hs hRadius hRG hRA hRH hδ
        (fun i => f i sample) (fun i => hf i sample)
        (fun i z hz => hAnalytic P hP hDegree (left i) (hLeft₂ i) z hz)
        hEnvelopeAll hH hHBound hCell hFirst
      have hBound' : (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) a b : ℝ) ≤
          cost sample / Real.log (R / (2 * L)) := by
        change (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) a b : ℝ) ≤
          (∑ i : Fin m, Real.log (2 * (1 + f i sample) /
            ‖filteredGaussianComplexProcess P sample (gaussianShortCellGrid (left i) L s ⟨0, hs⟩ : ℂ)‖)) /
              Real.log (R / (2 * L)) at hBound
        simpa only [hFirstNorm] using hBound
      have hLogPos : 0 < Real.log (R / (2 * L)) :=
        Real.log_pos ((one_lt_div (mul_pos (by norm_num) hL)).mpr hRadius)
      have hCostLarge := (lt_div_iff₀ hLogPos).mp (hCount.trans_le hBound')
      have hThreshold := mul_le_mul_of_nonneg_right hCost (zero_le_one.trans hT)
      change 8 * (D + 2) * T ≤ cost sample
      exact hThreshold.trans (by nlinarith only [hCostLarge])
  calc
    _ ≤ gaussianCoefficientMeasure.real (small ∪ large) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    _ ≤ gaussianCoefficientMeasure.real small + gaussianCoefficientMeasure.real large := measureReal_union_le small large
    _ ≤ Real.exp (-(D + 1) * T) + Real.exp (-(D + 1) * T) := add_le_add hSmallProb hLargeProb
    _ = 2 * Real.exp (-(D + 1) * T) := by ring
    _ ≤ 2 * Real.exp (-D * T) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hT])) (by norm_num)

theorem filtered_gaussian_perturbation_uniform_count (k : ℕ) {κ c₀ C₀ rH ε : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hrH : 0 < rH) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b → b - a ≤ C₀ * (1 + T ^ κ) →
      ∃ E : Set (ℕ → ℝ), gaussianCoefficientMeasure.real E ≤ 2 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b rH) →
          (∀ z ∈ closedRealTube a b rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H) a b ∧
            (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) a b : ℝ) ≤ ε * T := by
  classical
  filter_upwards [filtered_gaussian_perturbation_root_tail k hκ hκ₁ hc₀ hC₀ hrH hε D] with T hTail
  intro P hP hDegree a b ha hab hLength
  refine ⟨filteredPerturbationRootEvent P a b rH c₀ κ ε T, hTail P hP hDegree a b ha hab hLength, ?_⟩
  intro sample hGood H hH hBound
  have hNot : ¬ (¬ RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H) a b ∨
      ε * T < (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) a b : ℝ)) :=
    fun h => hGood ⟨H, hH, hBound, h⟩
  exact ⟨by by_contra h; exact hNot (Or.inl h), le_of_not_gt (fun h => hNot (Or.inr h))⟩

end KacFiniteMomentLimitSet
