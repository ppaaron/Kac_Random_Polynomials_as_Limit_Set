import KacFiniteMomentLimitSet.FiniteMomentNonconcentration
import KacFiniteMomentLimitSet.ConditionalTruncation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem smallCoefficientLaw_real_apply {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (B : ℝ) (A : Set ℝ) :
    (smallCoefficientLaw ν B).real A = (ν.real (truncationSet B))⁻¹ * ν.real (truncationSet B ∩ A) := by
  rw [measureReal_def, smallCoefficientLaw, ProbabilityTheory.cond_apply (truncationSet_measurable B),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

theorem smallCoefficientLaw_interval_gap {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r p B : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hGap : ∀ z : ℝ, ν.real (Icc (z - r) (z + r)) ≤ 1 - p)
    (hMass : 1 - p / 2 ≤ ν.real (truncationSet B)) :
    ∀ z : ℝ, (smallCoefficientLaw ν B).real (Icc (z - r) (z + r)) ≤ 1 - p / 2 := by
  intro z
  have hq : 0 < ν.real (truncationSet B) := by linarith only [hMass, hp₁]
  rw [smallCoefficientLaw_real_apply, ← div_eq_inv_mul]
  apply (div_le_iff₀ hq).mpr
  have hNum := (measureReal_mono (inter_subset_right :
    truncationSet B ∩ Icc (z - r) (z + r) ⊆ Icc (z - r) (z + r))).trans (hGap z)
  have hProduct := mul_le_mul_of_nonneg_left hMass (show 0 ≤ 1 - p / 2 by linarith only [hp₁])
  nlinarith only [hNum, hProduct, sq_nonneg p]

theorem exists_uniform_capped_interval_nonconcentration
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ L r η : ℝ, 1 ≤ L ∧ 0 < r ∧ 0 < η ∧ η < 1 ∧
      ∀ B : ℝ, L ≤ B →
        1 / 2 ≤ ν.real (truncationSet B) ∧
        ∀ z : ℝ, (smallCoefficientLaw ν B).real (Icc (z - r) (z + r)) ≤ 1 - η := by
  have hAbs : Integrable (fun x : ℝ => |x|) ν := by
    simpa only [Real.rpow_one] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 1) hp hM
  have hId : Integrable (fun x : ℝ => x) ν :=
    (integrable_norm_iff measurable_id.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using hAbs)
  obtain ⟨r, η, hr, hη, hη₁, hGap⟩ :=
    exists_coefficient_interval_nonconcentration_of_integrable hId hMean hSecond
  have hpPos : 0 < p := zero_lt_one.trans_le hp
  have hLimit : Tendsto (fun B : ℝ => (∫ x : ℝ, |x| ^ p ∂ν) / B ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hpPos)
  have hEventually : ∀ᶠ B : ℝ in atTop,
      1 ≤ B ∧ 1 - η / 2 ≤ ν.real (truncationSet B) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hLimit.eventually (eventually_le_nhds (half_pos hη))] with B hB hBudget
    have hTail := measure_abs_gt_le_power_moment hpPos (zero_lt_one.trans_le hB) hM
    have hCompl : (truncationSet B)ᶜ = {x : ℝ | B < |x|} := by ext x; simp [truncationSet]
    have hSum := probReal_add_probReal_compl (μ := ν) (truncationSet_measurable B)
    rw [hCompl] at hSum
    exact ⟨hB, by linarith only [hSum, hTail, hBudget]⟩
  obtain ⟨L, hL⟩ := eventually_atTop.mp hEventually
  refine ⟨max 1 L, r, η / 2, le_max_left _ _, hr, half_pos hη, by linarith only [hη₁], ?_⟩
  intro B hB
  have hMass := (hL B ((le_max_right 1 L).trans hB)).2
  refine ⟨by linarith only [hMass, hη₁], smallCoefficientLaw_interval_gap hη hη₁.le hGap hMass⟩

end KacFiniteMomentLimitSet
