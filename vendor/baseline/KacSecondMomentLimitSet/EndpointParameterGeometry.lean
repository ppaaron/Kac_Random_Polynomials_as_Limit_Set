import KacSecondMomentLimitSet.EndpointRootParameters
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem endpoint_real_parameter_geometry {B : ℝ} (hB : 0 ≤ B) (C : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      (endpointSpatialDepth B T : ℝ) * Real.log 2 ≤ T / 2 ∧
      4 * (endpointAnchorDimension B C T : ℝ) ≤ Real.exp (T / 2) ∧
      4 * (endpointSpatialCount B T : ℝ) * Real.exp (1 / 2) ≤ Real.exp T := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : Tendsto (fun T : ℝ => (endpointSpatialCount B T : ℝ) / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using endpointSpatialCount_div_rpow_zero hB (by norm_num : (0 : ℝ) < 1)
  have hD : Tendsto (fun T : ℝ => (endpointAnchorDimension B C T : ℝ) / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using endpointAnchorDimension_div_rpow_zero hB (by norm_num : (0 : ℝ) < 1) C
  have hHalf := ((Real.tendsto_exp_div_pow_atTop 1).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually (eventually_ge_atTop (8 : ℝ))
  have hFull := (Real.tendsto_exp_div_pow_atTop 1).eventually (eventually_ge_atTop (4 * Real.exp (1 / 2)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hHalf, hFull,
    hJ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < 1 / (2 * Real.log 2))),
    hJ.eventually (eventually_le_nhds zero_lt_one), hD.eventually (eventually_le_nhds zero_lt_one)]
    with T hT hHalf hFull hJLog hJOne hDOne
  simp only [pow_one, Function.comp_apply, id_eq] at hHalf hFull
  have hExpHalf : 4 * T ≤ Real.exp (T / 2) := by
    have hh := (le_div_iff₀ (show 0 < T / 2 by positivity)).mp hHalf
    linarith only [hh]
  have hExpFull : (4 * Real.exp (1 / 2)) * T ≤ Real.exp T := (le_div_iff₀ hT).mp hFull
  have hJBound := (div_le_iff₀ hT).mp hJLog
  have hJCost : (endpointSpatialCount B T : ℝ) * Real.log 2 ≤ T / 2 := by
    have hh := mul_le_mul_of_nonneg_right hJBound hLog.le
    convert hh using 1 <;> field_simp [hLog.ne'] <;> ring
  have hDepthCount : (endpointSpatialDepth B T : ℝ) ≤ endpointSpatialCount B T := Nat.cast_le.mpr (Nat.le_succ _)
  have hDLinear : (endpointAnchorDimension B C T : ℝ) ≤ T := by simpa only [one_mul] using (div_le_iff₀ hT).mp hDOne
  have hJLinear : (endpointSpatialCount B T : ℝ) ≤ T := by simpa only [one_mul] using (div_le_iff₀ hT).mp hJOne
  refine ⟨(mul_le_mul_of_nonneg_right hDepthCount hLog.le).trans hJCost, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hDLinear (by norm_num : (0 : ℝ) ≤ 4)).trans hExpHalf
  · have hh := mul_le_mul_of_nonneg_left hJLinear (show 0 ≤ 4 * Real.exp (1 / 2) by positivity)
    nlinarith only [hh, hExpFull]

theorem endpoint_dyadic_parameter_geometry {B : ℝ} (hB : 0 ≤ B) (C : ℕ) :
    ∀ᶠ b : ℕ in atTop,
      endpointSpatialDepth B (dyadicLogScale b) ≤ b ∧
      4 * endpointAnchorDimension B C (dyadicLogScale b) ≤ 2 ^ (b - endpointSpatialDepth B (dyadicLogScale b)) ∧
      Real.exp (dyadicLogScale b / 2) ≤ ((2 ^ (b - endpointSpatialDepth B (dyadicLogScale b)) : ℕ) : ℝ) ∧
      4 * (endpointSpatialCount B (dyadicLogScale b) : ℝ) * Real.exp (1 / 2) ≤ Real.exp (dyadicLogScale b) := by
  filter_upwards [dyadicLogScale_tendsto.eventually (endpoint_real_parameter_geometry hB C),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with b hGeometry hT
  let T := dyadicLogScale b
  let S := endpointSpatialDepth B T
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSbReal : (S : ℝ) ≤ b := by
    have hh : (S : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 := by
      have hCost : (S : ℝ) * Real.log 2 ≤ T / 2 := hGeometry.1
      have hNonneg : 0 ≤ T := hT
      have hEq : T = (b : ℝ) * Real.log 2 := dyadicLogScale_eq b
      linarith only [hCost, hNonneg, hEq]
    nlinarith only [hh, hLog]
  have hSb : S ≤ b := Nat.cast_le.mp hSbReal
  have hPower : ((2 ^ (b - S) : ℕ) : ℝ) = Real.exp (T - (S : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ (b - S) = Real.exp (((b - S : ℕ) : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
    congr 1
    rw [Nat.cast_sub hSb]
    dsimp only [T]
    rw [dyadicLogScale_eq]
    ring
  have hScale : Real.exp (T / 2) ≤ ((2 ^ (b - S) : ℕ) : ℝ) := by
    rw [hPower]
    exact Real.exp_le_exp.mpr (by linarith only [hGeometry.1])
  have hDimension : 4 * endpointAnchorDimension B C T ≤ 2 ^ (b - S) := by
    have hh := hGeometry.2.1.trans hScale
    exact_mod_cast hh
  exact ⟨hSb, hDimension, hScale, hGeometry.2.2⟩

end KacSecondMomentLimitSet
