import KacFiniteMomentLimitSet.ShortCellSamplingBudget

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def squareRootCellSampleNumber (h : ℕ) : ℕ := ⌈Real.sqrt (h : ℝ)⌉₊

theorem squareRootCellSampleNumber_bounds {h : ℕ} (hh : 1 ≤ h) :
    1 ≤ squareRootCellSampleNumber h ∧ Real.sqrt (h : ℝ) ≤ (squareRootCellSampleNumber h : ℝ) ∧
      (squareRootCellSampleNumber h : ℝ) ≤ 2 * Real.sqrt (h : ℝ) := by
  have hH : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hRoot : 1 ≤ Real.sqrt (h : ℝ) := Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hH)
  refine ⟨Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hRoot), Nat.le_ceil _, ?_⟩
  have hCeil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (h : ℝ))
  change (squareRootCellSampleNumber h : ℝ) < Real.sqrt (h : ℝ) + 1 at hCeil
  linarith only [hCeil, hRoot]

theorem eventually_square_root_sampling_exponential {B L c : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hc : 0 < c) :
    ∀ᶠ h : ℕ in atTop, let s := squareRootCellSampleNumber h
      Real.exp (B * (s : ℝ) * ((s : ℝ) + 1) / L) * (4 * Real.exp (-c * (h : ℝ))) ^ s ≤
        Real.exp (-(c / 2) * ((h : ℝ) * Real.sqrt (h : ℝ))) := by
  let C : ℝ := 2 * B / L + Real.log 4
  have hC : 0 ≤ C := add_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hGrow : Tendsto (fun h : ℕ => Real.sqrt (h : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hGrow.eventually (eventually_ge_atTop (8 * C / c)), eventually_ge_atTop (1 : ℕ)]
    with h hGrowth hh
  let s := squareRootCellSampleNumber h
  have hs := squareRootCellSampleNumber_bounds hh
  have hSquare : (s : ℝ) ^ 2 ≤ 4 * (h : ℝ) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hs.2.2 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
    nlinarith only [h]
  have hCost := short_cell_sampling_factor_bound hB.le hL s hs.1 (c * (h : ℝ))
  have hProduct := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hGrowth) (Nat.cast_nonneg (α := ℝ) h)
  have hMain := mul_le_mul_of_nonneg_right hs.2.1 (mul_nonneg hc.le (Nat.cast_nonneg h))
  have hOverhead := mul_le_mul_of_nonneg_left hSquare hC
  have hExponent : -(s : ℝ) * (c * (h : ℝ)) + C * (s : ℝ) ^ 2 ≤
      -(c / 2) * ((h : ℝ) * Real.sqrt (h : ℝ)) := by
    change Real.sqrt (h : ℝ) * (c * (h : ℝ)) ≤ (s : ℝ) * (c * (h : ℝ)) at hMain
    nlinarith only [hProduct, hMain, hOverhead]
  dsimp only [C] at hExponent
  have hFinal := hCost.trans (Real.exp_le_exp.mpr hExponent)
  simpa only [neg_mul] using hFinal

end KacFiniteMomentLimitSet
