import KacFiniteMomentLimitSet.SparseCoreWindow
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sparseCoreLeft_nonneg (T q : ℝ) : 0 ≤ sparseCoreLeft T q := by
  have h := Real.log_natCast_nonneg (sparseBlockScale T q)
  dsimp only [sparseCoreLeft]
  linarith only [h]

theorem sparseCoreLeft_div_tendsto_zero (q : ℝ → ℕ)
    (hq : ∀ T, 1 ≤ q T) (hTop : Tendsto q atTop atTop) :
    Tendsto (fun T : ℝ => sparseCoreLeft T (q T : ℝ) / T) atTop (𝓝 0) := by
  have hqTop : Tendsto (fun T : ℝ => (q T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hTop
  have hInv : Tendsto (fun T : ℝ => (1 : ℝ) / (2 * (q T : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hqTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hConst : Tendsto (fun T : ℝ => (Real.log 2 / 2 + 1) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ sparseCoreLeft T (q T : ℝ) / T ∧
      sparseCoreLeft T (q T : ℝ) / T ≤ 1 / (2 * (q T : ℝ)) + (Real.log 2 / 2 + 1) / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hqPos : 0 < (q T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hq T))
    have hUpper := sparseBlockScale_log_upper hT.le hqPos
    have hUpper' : sparseCoreLeft T (q T : ℝ) ≤ (T / (q T : ℝ) + Real.log 2) / 2 + 1 := by
      dsimp only [sparseCoreLeft]
      linarith only [hUpper]
    refine ⟨div_nonneg (sparseCoreLeft_nonneg _ _) hT.le,
      (div_le_div_of_nonneg_right hUpper' hT.le).trans_eq ?_⟩
    field_simp
    <;> ring
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2))
    (by simpa only [zero_add] using hInv.add hConst)

end KacFiniteMomentLimitSet
