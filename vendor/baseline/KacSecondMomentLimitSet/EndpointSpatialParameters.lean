import KacFiniteMomentLimitSet.InitialWindowScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def endpointSpatialDepth (B T : ℝ) : ℕ := ⌈(B / Real.log 2) * Real.log T⌉₊

noncomputable def endpointSpatialCount (B T : ℝ) : ℕ := endpointSpatialDepth B T + 1

theorem endpointSpatialCount_cast_tendsto {B : ℝ} (hB : 0 < B) :
    Tendsto (fun T : ℝ => (endpointSpatialCount B T : ℝ)) atTop atTop := by
  have hCoeff : 0 < B / Real.log 2 := div_pos hB (Real.log_pos (by norm_num))
  have hTop := Real.tendsto_log_atTop.const_mul_atTop hCoeff
  apply tendsto_atTop_mono _ hTop
  intro T
  exact (Nat.le_ceil ((B / Real.log 2) * Real.log T)).trans
    (Nat.cast_le.mpr (Nat.le_succ (endpointSpatialDepth B T)))

theorem endpointSpatialCount_upper {B T : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ T) :
    (endpointSpatialCount B T : ℝ) ≤ (B / Real.log 2) * Real.log T + 2 := by
  have hCoeff : 0 ≤ B / Real.log 2 := div_nonneg hB (Real.log_pos (by norm_num)).le
  have hCeil := Nat.ceil_lt_add_one (mul_nonneg hCoeff (Real.log_nonneg hT))
  simp only [endpointSpatialCount, endpointSpatialDepth, Nat.cast_add, Nat.cast_one]
  exact le_of_lt (by linarith only [hCeil])

theorem endpointSpatialCount_div_rpow_zero {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    Tendsto (fun T : ℝ => (endpointSpatialCount B T : ℝ) / T ^ η) atTop (𝓝 0) := by
  have hLog := (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero
  have hConst : Tendsto (fun T : ℝ => (2 : ℝ) / T ^ η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hη)
  have hUpper : Tendsto (fun T : ℝ => (B / Real.log 2) * (Real.log T / T ^ η) + 2 / T ^ η) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hLog.const_mul (B / Real.log 2)).add hConst
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hT _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hh := div_le_div_of_nonneg_right (endpointSpatialCount_upper hB hT) (Real.rpow_nonneg (zero_le_one.trans hT) η)
    exact hh.trans_eq (by ring)

theorem endpointSpatialDepth_power_bounds {B T : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ T) :
    T ^ B ≤ (2 : ℝ) ^ endpointSpatialDepth B T ∧
      (2 : ℝ) ^ endpointSpatialDepth B T ≤ 2 * T ^ B := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLower := Nat.le_ceil ((B / Real.log 2) * Real.log T)
  have hUpper := (Nat.ceil_lt_add_one (mul_nonneg (div_nonneg hB hLog.le) (Real.log_nonneg hT))).le
  have hLowerLog : B * Real.log T ≤ (endpointSpatialDepth B T : ℝ) * Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hLower hLog.le
    convert hh using 1 <;> field_simp [hLog.ne'] <;> ring
  have hUpperLog : (endpointSpatialDepth B T : ℝ) * Real.log 2 ≤ B * Real.log T + Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hUpper hLog.le
    convert hh using 1 <;> field_simp [hLog.ne'] <;> ring
  have hPower : (2 : ℝ) ^ endpointSpatialDepth B T = Real.exp ((endpointSpatialDepth B T : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hPower, Real.rpow_def_of_pos hTpos]
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith only [hLowerLog])
  · calc
      _ ≤ Real.exp (B * Real.log T + Real.log 2) := Real.exp_le_exp.mpr hUpperLog
      _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring

end KacSecondMomentLimitSet
