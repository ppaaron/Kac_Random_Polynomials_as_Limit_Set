import KacSecondMomentLimitSet.CoreUnitAnnulusScales

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def secondMomentCoreCellCount (T : ℝ) : ℕ :=
  ⌊T / 2 - 4 * Real.log T - 1 / 2000⌋₊

theorem secondMomentCoreCellCount_geometry :
    ∀ᶠ T : ℝ in atTop,
      (secondMomentCoreCellCount T : ℝ) ≤ T / 2 ∧
      3 * Real.log T + (secondMomentCoreCellCount T : ℝ) + 1 / 2000 ≤ gaussianCoreRight T ∧
      gaussianCoreRight T - 1 / 2000 - 1 < 3 * Real.log T + (secondMomentCoreCellCount T : ℝ) := by
  have hLimit : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLimit.eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with T hT hRatio
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hLog : Real.log T ≤ T / 16 := by
    have hh := (div_le_iff₀ hTpos).mp hRatio
    linarith only [hh]
  have hNonneg : 0 ≤ T / 2 - 4 * Real.log T - 1 / 2000 := by linarith only [hLog, hT]
  have hFloor : (secondMomentCoreCellCount T : ℝ) ≤ T / 2 - 4 * Real.log T - 1 / 2000 := Nat.floor_le hNonneg
  have hLower : T / 2 - 4 * Real.log T - 1 / 2000 < (secondMomentCoreCellCount T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLogNonneg := Real.log_nonneg hT
  refine ⟨by linarith only [hFloor, hLogNonneg], ?_, ?_⟩
  · unfold gaussianCoreRight
    linarith only [hFloor]
  · unfold gaussianCoreRight
    linarith only [hLower]

theorem secondMomentCoreCellCount_div_tendsto :
    Tendsto (fun T : ℝ => (secondMomentCoreCellCount T : ℝ) / T) atTop (𝓝 (1 / 2)) := by
  have hLog : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hBoundLimit : Tendsto (fun T : ℝ => 4 * (Real.log T / T) + (1 / 2000 + 1) / T) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hLog.const_mul 4).add (tendsto_const_nhds.div_atTop tendsto_id)
  have hBounds : ∀ᶠ T : ℝ in atTop,
      0 ≤ 1 / 2 - (secondMomentCoreCellCount T : ℝ) / T ∧
        1 / 2 - (secondMomentCoreCellCount T : ℝ) / T ≤ 4 * (Real.log T / T) + (1 / 2000 + 1) / T := by
    filter_upwards [secondMomentCoreCellCount_geometry, eventually_gt_atTop (0 : ℝ)] with T hGeom hT
    have hUpper := (div_le_div_of_nonneg_right hGeom.1 hT.le)
    have hLower : T / 2 - 4 * Real.log T - (1 / 2000 + 1) ≤ (secondMomentCoreCellCount T : ℝ) := by
      unfold gaussianCoreRight at hGeom
      linarith only [hGeom.2.2]
    have hLowerDiv := div_le_div_of_nonneg_right hLower hT.le
    have hHalf : (T / 2) / T = (1 / 2 : ℝ) := by field_simp
    have hExpand : (T / 2 - 4 * Real.log T - (1 / 2000 + 1)) / T =
        1 / 2 - (4 * (Real.log T / T) + (1 / 2000 + 1) / T) := by field_simp <;> ring
    rw [hHalf] at hUpper
    rw [hExpand] at hLowerDiv
    exact ⟨by linarith only [hUpper], by linarith only [hLowerDiv]⟩
  have hError := squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hBoundLimit
  have hResult := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))).sub hError
  convert hResult using 1
  · funext T
    ring
  · norm_num

end KacSecondMomentLimitSet
