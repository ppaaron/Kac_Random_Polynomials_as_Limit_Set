import KacChapterSeven.StageFamily

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from UniformCappedCoefficientLaws.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Set
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_capped_coefficient_laws
    {A : ℝ} (hA : 0 < A) :
    ∃ L r η : ℝ, 1 ≤ L ∧ 0 < r ∧ 0 < η ∧ η < 1 ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost A ν →
      (∀ B : ℝ, L ≤ B →
        1 / 2 ≤ ν.real (truncationSet B) ∧ IsProbabilityMeasure (smallCoefficientLaw ν B) ∧
        Integrable (fun x : ℝ => x) (smallCoefficientLaw ν B) ∧
        Integrable (fun x : ℝ => x ^ 2) (smallCoefficientLaw ν B) ∧
        |truncationMean ν B| ≤ B ∧
        (∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) ≤ 2 ∧ truncationVariance ν B ≤ 2 ∧
        truncationMean ν B ^ 2 ≤ 4 * ν.real {x : ℝ | B < |x|} ∧
        (∀ᵐ x ∂smallCoefficientLaw ν B, |x - truncationMean ν B| ≤ 2 * B) ∧
        (∫ x : ℝ, x - truncationMean ν B ∂smallCoefficientLaw ν B) = 0 ∧
        ∀ z : ℝ, (smallCoefficientLaw ν B).real (Icc (z - r) (z + r)) ≤ 1 - η) ∧
      ∀ N : ℕ, (∑ i ∈ Finset.range N, truncationMean ν (outlierThreshold L i) ^ 2) ≤ 4 / L ^ 2 := by
  let L : ℝ := 2
  have hL : 1 ≤ L := by norm_num [L]
  refine ⟨L, intervalRadius A, 1/4, hL, by unfold intervalRadius; positivity, by norm_num, by norm_num, ?_⟩
  intro ν _ hν
  obtain ⟨hSq,hMean,hSecond⟩ := stage_moments hν
  have hId := finite_second_moment_integrable hSq
  have hM := finite_second_moment_abs_rpow_two hSq
  have hpOne : (1:ℝ) ≤ 2 := by norm_num
  have hp : (2:ℝ) ≤ 2 := le_rfl
  have hGap (B : ℝ) (hB : L ≤ B) := stage_capped_gap hν hB
  constructor
  · intro B hB
    have hMass := (hGap B hB).1
    have hMu := truncationMean_abs_le_cutoff hpOne hM hMass
    refine ⟨hMass, smallCoefficientLaw_probability (truncation_mass_ne_zero hMass),
      conditional_id_integrable hpOne hM hMass, conditional_square_integrable hp hM hMass,
      hMu, capped_second_moment_le_two hSq hSecond.le hMass, capped_centered_variance_le_two hp hM hSecond.le hMass,
      capped_mean_square_le_four_tail hId hSq hMean hSecond.le hMass, ?_,
      conditional_centered_mean_zero hpOne hM hMass, (hGap B hB).2⟩
    filter_upwards [smallCoefficientLaw_ae_bounded ν B] with x hx
    exact (abs_sub x (truncationMean ν B)).trans (by linarith only [hx, hMu])
  · exact finite_capped_mean_square_budget (zero_lt_one.trans_le hL) hId hSq hMean hSecond
      (fun i => (hGap _ (outlierThreshold_minimum (zero_lt_one.trans_le hL).le i)).1)

end KacChapterSeven
