import KacSecondMomentLimitSet.SecondMomentEndpointBlockTail
import KacSecondMomentLimitSet.EndpointNormalizedBoxBudget

set_option autoImplicit false

open MeasureTheory KacLimitSet2611

namespace KacSecondMomentLimitSet

noncomputable def endpointDimensionFactor (r p : ℝ) (d : ℕ) : ℝ :=
  (40 / (1 - Real.exp (-(1 / 4 : ℝ))) * max 1 r⁻¹ / Real.sqrt p) *
    (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3)

noncomputable def endpointBlockUpperBudget (r p : ℝ) (b S d h : ℕ) : ℝ :=
  1024 * Real.exp 1 ^ 2 * (2 : ℝ) ^ S * Real.exp (-(2 * endpointDecayRate * (h : ℝ))) +
    4 * (2 : ℝ) ^ b * ((S : ℝ) + 1) * Real.exp (1 / 2) *
      (endpointDimensionFactor r p d *
        (1 / Real.sqrt ((2 ^ (b - S) : ℕ) : ℝ) + Real.exp (-(endpointDecayRate * (h : ℝ))))) ^ d

theorem second_moment_endpoint_explicit_block_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ r p : ℝ, 0 < r ∧ 0 < p ∧ p < 1 ∧
      ∀ (b S d h : ℕ), S ≤ b → 2 ≤ d → 4 * d ≤ 2 ^ (b - S) →
        (iidCoefficientMeasure ν).real (endpointBlockRootEvent b S h) ≤ endpointBlockUpperBudget r p b S d h := by
  obtain ⟨r, p, hr, hp, hpOne, hBlock⟩ := second_moment_all_degree_endpoint_block_tail hM hMean hSecond
  refine ⟨r, p, hr, hp, hpOne, ?_⟩
  intro b S d h hSb hd hMin
  let m₀ := (2 : ℕ) ^ (b - S)
  have hm₀ : 0 < m₀ := by dsimp only [m₀]; positivity
  have hH := endpointPrefixHeight_pos hm₀ h
  have hRatio : (2 : ℝ) ^ b / (m₀ : ℝ) = (2 : ℝ) ^ S := by
    dsimp only [m₀]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ b = (2 : ℝ) ^ (b - S) * (2 : ℝ) ^ S by rw [← pow_add, Nat.sub_add_cancel hSb]]
    field_simp
  have hPrefix := endpoint_prefix_height_cost hm₀ h ((2 : ℝ) ^ b)
  rw [hRatio] at hPrefix
  have hRoots := endpoint_strip_height_budget hr hp b S d h hSb hd hMin
  have hRootsMul := mul_le_mul_of_nonneg_left hRoots (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ b)
  have hOriginal := hBlock b S d h hSb hd hMin (endpointPrefixHeight m₀ h) hH
  apply hOriginal.trans
  have hh := add_le_add hPrefix.le hRootsMul
  exact hh.trans_eq (by unfold endpointBlockUpperBudget endpointDimensionFactor; ring)

end KacSecondMomentLimitSet
