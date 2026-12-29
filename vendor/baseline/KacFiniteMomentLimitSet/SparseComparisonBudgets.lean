import KacFiniteMomentLimitSet.ShortCellSamplingScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_sparse_large_separation {κ c₀ : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∀ᶠ T : ℝ in atTop,
      Real.exp (T ^ (κ / 2)) + 1 ≤ Real.exp (2 * c₀ * T ^ κ) ∧
        Real.exp (-c₀ * T ^ κ) ≤ 1 := by
  have hGrowth := (tendsto_rpow_atTop (half_pos hκ)).eventually (eventually_ge_atTop (1 / c₀))
  filter_upwards [hGrowth, eventually_ge_atTop (1 : ℝ)] with T hGrowth hT
  have hTPos : 0 < T := zero_lt_one.trans_le hT
  have hPower : T ^ (κ / 2) * T ^ (κ / 2) = T ^ κ := by
    rw [← Real.rpow_add hTPos]
    congr 1
    ring
  have hU : 1 ≤ T ^ (κ / 2) := Real.one_le_rpow hT (half_pos hκ).le
  have hFactor := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc₀).mp hGrowth)
    (Real.rpow_nonneg hTPos.le (κ / 2))
  have hScale : T ^ (κ / 2) ≤ c₀ * T ^ κ := by
    calc
      _ ≤ (T ^ (κ / 2) * c₀) * T ^ (κ / 2) := by simpa only [one_mul] using hFactor
      _ = _ := by calc
        _ = c₀ * (T ^ (κ / 2) * T ^ (κ / 2)) := by ring
        _ = _ := by rw [hPower]
  have hExp : 2 ≤ Real.exp (c₀ * T ^ κ) := by
    linarith only [hU.trans hScale, Real.add_one_le_exp (c₀ * T ^ κ)]
  have hCompare := Real.exp_le_exp.mpr hScale
  have hSquare : Real.exp (2 * c₀ * T ^ κ) = Real.exp (c₀ * T ^ κ) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  refine ⟨by rw [hSquare]; nlinarith only [hExp, hCompare], ?_⟩
  apply Real.exp_le_one_iff.mpr
  have hNonneg := mul_nonneg hc₀.le (Real.rpow_nonneg hTPos.le κ)
  linarith only [hNonneg]

theorem eventually_sublinear_cell_root_loss {κ C ε : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hC : 0 < C) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (1 + T ^ κ) → (k : ℝ) * (m : ℝ) ≤ ε * T := by
  filter_upwards [eventually_rpow_below_linear hκ₁ hε (2 * (k : ℝ) * C),
    eventually_ge_atTop (1 : ℝ)] with T hSmall hT
  intro m hm
  have hU : 1 ≤ T ^ κ := Real.one_le_rpow hT hκ.le
  have hBound : (m : ℝ) ≤ 2 * C * T ^ κ := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hU] : 1 + T ^ κ ≤ 2 * T ^ κ) hC.le
    exact hm.trans (by nlinarith only [h])
  have hMul := mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  exact hMul.trans (by nlinarith only [hSmall])

end KacFiniteMomentLimitSet
