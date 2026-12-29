import KacFiniteMomentLimitSet.PaperStatements

set_option autoImplicit false

/-! The exponent reduction at the start of Section 4.4 preserves the
original hypothesis, including arbitrarily small positive delta. -/

open MeasureTheory

namespace KacFiniteMomentLimitSet

theorem exists_exponent_between_two_and_three
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : HasFinitePowerMoment ν) :
    ∃ p : ℝ, 2 < p ∧ p < 3 ∧ Integrable (fun x : ℝ => |x| ^ p) ν := by
  obtain ⟨δ, hδ, hM⟩ := h
  let γ := min δ (1 / 2 : ℝ)
  have hγ : 0 < γ := lt_min hδ (by norm_num)
  have hγ₁ : γ ≤ (1 / 2 : ℝ) := min_le_right _ _
  refine ⟨2 + γ, by linarith, by linarith, ?_⟩
  exact KacLimitSet2611.integrable_abs_rpow_of_le measurable_id
    (by linarith) (by dsimp [γ]; linarith [min_le_left δ (1 / 2 : ℝ)]) hM

theorem finitePowerMoment_of_exponential
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : KacLimitSet2611.HasAbsoluteExponentialMoment ν) : HasFinitePowerMoment ν := by
  obtain ⟨a, ha, hE⟩ := h
  refine ⟨1, by norm_num, ?_⟩
  have hI := KacLimitSet2611.integrable_abs_pow_of_abs_exp ha hE 3
  convert hI using 1 <;> norm_num

/-- Gamma from (B.58). These identities also fix the exponents in (B.62). -/
noncomputable def tailExponent (p : ℝ) : ℝ := (p - 2) / (p + 2)

theorem tailExponent_pos {p : ℝ} (hp : 2 < p) : 0 < tailExponent p := by
  unfold tailExponent
  apply div_pos <;> linarith

theorem tailExponent_lt_one_fifth {p : ℝ} (hp : 2 < p) (hp₁ : p < 3) :
    tailExponent p < 1 / 5 := by
  unfold tailExponent
  apply (div_lt_iff₀ (by linarith : 0 < p + 2)).mpr
  linarith

theorem tailExponent_identities {p : ℝ} (hp : 2 < p) :
    2 * p / (p + 2) = 1 + tailExponent p ∧
    1 / 2 - 2 / (p + 2) = tailExponent p / 2 ∧
    2 * (2 - p) / (p + 2) = -2 * tailExponent p := by
  have h : p + 2 ≠ 0 := by linarith
  unfold tailExponent
  constructor
  · field_simp
    <;> ring
  constructor <;> field_simp <;> ring

end KacFiniteMomentLimitSet
