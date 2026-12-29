import KacFiniteMomentLimitSet.CappedCoefficientNonconcentration
import KacFiniteMomentLimitSet.CappedMeanBudget
import KacFiniteMomentLimitSet.ConditionalCoefficientExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

theorem outlierThreshold_minimum {L : ℝ} (hL : 0 ≤ L) (i : ℕ) : L ≤ outlierThreshold L i := by
  have hPower : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by norm_num)
  simpa only [outlierThreshold, mul_one] using mul_le_mul_of_nonneg_left hPower hL

theorem uniform_capped_coefficient_laws
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ L r η : ℝ, 1 ≤ L ∧ 0 < r ∧ 0 < η ∧ η < 1 ∧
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
  have hpOne : 1 ≤ p := by linarith only [hp]
  have hAbs : Integrable (fun x : ℝ => |x|) ν := by
    simpa only [Real.rpow_one] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 1) hpOne hM
  have hId : Integrable (fun x : ℝ => x) ν :=
    (integrable_norm_iff measurable_id.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using hAbs)
  have hSq : Integrable (fun x : ℝ => x ^ 2) ν := by
    simpa only [Real.rpow_two, sq_abs] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 2) hp hM
  obtain ⟨L, r, η, hL, hr, hη, hηOne, hGap⟩ :=
    exists_uniform_capped_interval_nonconcentration hpOne hM hMean hSecond
  refine ⟨L, r, η, hL, hr, hη, hηOne, ?_, ?_⟩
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

end KacFiniteMomentLimitSet
