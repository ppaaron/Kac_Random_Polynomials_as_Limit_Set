import KacFiniteMomentLimitSet.TransferWindowScales
import KacFiniteMomentLimitSet.DyadicBlockLifting
import KacFiniteMomentLimitSet.RightTransitionIndices
import KacLimitSet2611.KacMainWindowC1Comparison

set_option autoImplicit false

open Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem shifted_rpow_div_tendsto_zero (c : ℝ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    Tendsto (fun T : ℝ => (T + c) ^ β / T) atTop (𝓝 0) := by
  have hLimit : Tendsto (fun T : ℝ => 2 * (T ^ β / T)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero] using (tendsto_rpow_ratio_zero hβ₁).const_mul 2
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ (T + c) ^ β / T ∧ (T + c) ^ β / T ≤ 2 * (T ^ β / T) := by
    filter_upwards [eventually_ge_atTop (max 1 |c|)] with T hT
    have hOne : 1 ≤ T := (le_max_left _ _).trans hT
    have hAbs : |c| ≤ T := (le_max_right _ _).trans hT
    have hTpos : 0 < T := zero_lt_one.trans_le hOne
    have hBase : 0 ≤ T + c := by linarith only [neg_abs_le c, hAbs]
    have hTwo : T + c ≤ 2 * T := by linarith only [le_abs_self c, hAbs]
    have hPow : (T + c) ^ β ≤ 2 * T ^ β := by
      refine (Real.rpow_le_rpow hBase hTwo hβ.le).trans ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hTpos.le]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ₁.le
      rw [Real.rpow_one] at h
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hTpos.le _)
    refine ⟨div_nonneg (Real.rpow_nonneg hBase _) hTpos.le, ?_⟩
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hPow hTpos.le
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hLimit

noncomputable def transferLeftEdge (q : ℝ → ℕ) (T : ℝ) : ℝ :=
  (T + Real.log 2) ^ (15 / 16 : ℝ) + sparseCoreLeft T (q T : ℝ) + 2

noncomputable def transferRightEdge (T : ℝ) : ℝ := (T + Real.log 2) / 2

theorem transferLeftEdge_div_tendsto_zero (q : ℝ → ℕ)
    (hq : ∀ T, 1 ≤ q T) (hTop : Tendsto q atTop atTop) :
    Tendsto (fun T : ℝ => transferLeftEdge q T / T) atTop (𝓝 0) := by
  have h₁ := shifted_rpow_div_tendsto_zero (Real.log 2)
    (by norm_num : (0 : ℝ) < 15 / 16) (by norm_num : (15 / 16 : ℝ) < 1)
  have h₂ := sparseCoreLeft_div_tendsto_zero q hq hTop
  have h₃ : Tendsto (fun T : ℝ => (2 : ℝ) / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [transferLeftEdge, add_div, zero_add] using (h₁.add h₂).add h₃

theorem transferLeftEdge_tendsto (q : ℝ → ℕ) : Tendsto (transferLeftEdge q) atTop atTop := by
  have hPower : Tendsto (fun T : ℝ => (T + Real.log 2) ^ (15 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  apply tendsto_atTop_mono' atTop (Filter.Eventually.of_forall (fun T => ?_)) hPower
  dsimp only [transferLeftEdge]
  linarith only [sparseCoreLeft_nonneg T (q T : ℝ)]

theorem transferRightEdge_length_tendsto :
    Tendsto (fun T : ℝ => transferRightEdge T - sparseCoreRight T) atTop atTop := by
  have h := tendsto_atTop_add_const_right _ (Real.log 2 / 2 + 6) Real.tendsto_log_atTop
  convert h using 1
  funext T
  dsimp only [transferRightEdge, sparseCoreRight, gaussianCoreRight]
  ring

theorem transferRightEdge_length_div_tendsto_zero :
    Tendsto (fun T : ℝ => (transferRightEdge T - sparseCoreRight T) / T) atTop (𝓝 0) := by
  have hLog : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hConst : Tendsto (fun T : ℝ => (Real.log 2 / 2 + 6) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  convert hLog.add hConst using 1
  · funext T
    dsimp only [transferRightEdge, sparseCoreRight, gaussianCoreRight]
    ring
  · ring

end KacFiniteMomentLimitSet
