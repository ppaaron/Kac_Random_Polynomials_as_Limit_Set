import KacFiniteMomentLimitSet.PowerMomentTruncation

set_option autoImplicit false

/-! The actual small-coefficient conditional distribution, with the
normalization factor retained in its mean and second-moment estimates. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

def truncationSet (B : ℝ) : Set ℝ := {x | |x| ≤ B}

theorem truncationSet_measurable (B : ℝ) : MeasurableSet (truncationSet B) :=
  measurableSet_le measurable_id.abs measurable_const

noncomputable def smallCoefficientLaw (ν : Measure ℝ) (B : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond ν (truncationSet B)

theorem smallCoefficientLaw_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B : ℝ} (hMass : ν (truncationSet B) ≠ 0) : IsProbabilityMeasure (smallCoefficientLaw ν B) :=
  cond_isProbabilityMeasure hMass

theorem smallCoefficientLaw_ae_bounded (ν : Measure ℝ) (B : ℝ) :
    ∀ᵐ x ∂smallCoefficientLaw ν B, |x| ≤ B := ae_cond_mem (truncationSet_measurable B)

theorem smallCoefficientLaw_integral (ν : Measure ℝ) (B : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂smallCoefficientLaw ν B) =
      (ν.real (truncationSet B))⁻¹ * ∫ x in truncationSet B, f x ∂ν := by
  rw [smallCoefficientLaw, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

theorem smallCoefficientLaw_integrable {ν : Measure ℝ} {B : ℝ}
    {f : ℝ → ℝ} (hMass : ν (truncationSet B) ≠ 0) (hf : Integrable f ν) :
    Integrable f (smallCoefficientLaw ν B) :=
  hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hMass)

theorem truncation_mass_lower_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 0 < B) (hp : 0 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hBudget : (∫ x : ℝ, |x| ^ p ∂ν) / B ^ p ≤ 1 / 2) :
    1 / 2 ≤ ν.real (truncationSet B) := by
  have hTail := measure_abs_gt_le_power_moment hp hB hM
  have hCompl : (truncationSet B)ᶜ = {x : ℝ | B < |x|} := by ext x; simp [truncationSet]
  have hSum := probReal_add_probReal_compl (μ := ν) (truncationSet_measurable B)
  rw [hCompl] at hSum
  linarith

theorem truncation_mass_ne_zero
    {ν : Measure ℝ} {B : ℝ} (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    ν (truncationSet B) ≠ 0 := by
  intro hZero
  have hReal : ν.real (truncationSet B) = 0 := by rw [measureReal_def, hZero, ENNReal.toReal_zero]
  linarith

theorem truncation_inverse_mass_le_two
    {ν : Measure ℝ} {B : ℝ} (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    (ν.real (truncationSet B))⁻¹ ≤ 2 := by
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hMass
  norm_num at h
  exact h

theorem eventually_truncation_mass_lower
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧ 1 / 2 ≤ ν.real (truncationSet B) := by
  have hLimit : Tendsto (fun B : ℝ => (∫ x : ℝ, |x| ^ p ∂ν) / B ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hLimit.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with B hB hBudget
  exact ⟨hB, truncation_mass_lower_bound (zero_lt_one.trans_le hB) hp hM hBudget⟩

noncomputable def truncationMean (ν : Measure ℝ) (B : ℝ) : ℝ := ∫ x : ℝ, x ∂smallCoefficientLaw ν B

theorem truncation_mean_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 0 < B) (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    |truncationMean ν B| ≤ 2 * (∫ x : ℝ, |x| ^ p ∂ν) * B ^ (1 - p) := by
  have hRaw := truncated_raw_mean_bound hB hp hM hMean
  have hInv := truncation_inverse_mass_le_two hMass
  rw [truncationMean, smallCoefficientLaw_integral, abs_mul, abs_inv,
    abs_of_nonneg measureReal_nonneg]
  have h := mul_le_mul hInv hRaw (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  convert h using 1 <;> ring

theorem truncation_raw_second_decomposition
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    (∫ x : ℝ in truncationSet B, x ^ 2 ∂ν) = 1 - (∫ x : ℝ in {x | B < |x|}, x ^ 2 ∂ν) := by
  have hI : Integrable (fun x : ℝ => x ^ 2) ν := by
    simpa only [Real.rpow_two, sq_abs] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 2) hp hM
  have hEq := integral_add_compl (truncationSet_measurable B) hI
  have hCompl : (truncationSet B)ᶜ = {x : ℝ | B < |x|} := by ext x; simp [truncationSet]
  rw [hCompl, hSecond] at hEq
  linarith

theorem truncation_second_moment_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 1 ≤ B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    |(∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) - 1| ≤
      4 * (∫ x : ℝ, |x| ^ p ∂ν) * B ^ (2 - p) := by
  let q := ν.real (truncationSet B)
  let M := ∫ x : ℝ, |x| ^ p ∂ν
  let v := ∫ x : ℝ in {x | B < |x|}, x ^ 2 ∂ν
  have hB₀ := zero_lt_one.trans_le hB
  have hq : 0 < q := by dsimp [q]; linarith
  have hC := truncation_inverse_mass_le_two hMass
  have hMp : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  have hv : 0 ≤ v := integral_nonneg (fun _ => sq_nonneg _)
  have hvB : v ≤ M * B ^ (2 - p) := by
    simpa only [mul_comm] using integral_second_tail_le hB₀ hp hM
  have hProb := measure_abs_gt_le_power_moment (show 0 < p by linarith) hB₀ hM
  have hCompl : (truncationSet B)ᶜ = {x : ℝ | B < |x|} := by ext x; simp [truncationSet]
  rw [← hCompl, probReal_compl_eq_one_sub (truncationSet_measurable B)] at hProb
  have hTail : 1 - q ≤ M * B ^ (2 - p) := by
    have hPow : B ^ (-p) ≤ B ^ (2 - p) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
    calc
      _ ≤ M / B ^ p := hProb
      _ = M * B ^ (-p) := by rw [Real.rpow_neg hB₀.le, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow hMp
  have hq₁ : q ≤ 1 := (measureReal_mono (subset_univ (truncationSet B))).trans_eq probReal_univ
  have hAlg : q⁻¹ * (1 - v) - 1 = q⁻¹ * ((1 - q) - v) := by field_simp [hq.ne']; ring
  rw [smallCoefficientLaw_integral, truncation_raw_second_decomposition hp hM hSecond]
  change |q⁻¹ * (1 - v) - 1| ≤ _
  rw [hAlg, abs_mul, abs_of_pos (inv_pos.mpr hq)]
  have hAbs : |(1 - q) - v| ≤ (1 - q) + v := by
    have h := abs_sub (1 - q) v
    rwa [abs_of_nonneg (sub_nonneg.mpr hq₁), abs_of_nonneg hv] at h
  calc
    _ ≤ 2 * ((1 - q) + v) := mul_le_mul hC hAbs (abs_nonneg _) (by norm_num)
    _ ≤ 4 * M * B ^ (2 - p) := by linarith only [hTail, hvB]

end KacFiniteMomentLimitSet
