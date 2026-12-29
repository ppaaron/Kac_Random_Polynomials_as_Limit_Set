import KacSecondMomentLimitSet.CoreUnitWindow
import KacFiniteMomentLimitSet.SparseLogCoordinate
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open Filter Set KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem secondMomentCore_endpoint_cover :
    ∀ᶠ b : ℕ in atTop,
      Icc (Real.tanh (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ))) 1 ⊆
        Icc (1 - (dyadicLogScale b) ^ (3 : ℝ) / (2 : ℝ) ^ b) 1 := by
  filter_upwards [dyadicLogScale_tendsto.eventually secondMomentCoreCellCount_geometry,
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (2 * Real.exp 3)),
    dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with b hGeometry hBig hT
  let T := dyadicLogScale b
  let v := 3 * Real.log T + (secondMomentCoreCellCount T : ℝ)
  have hEndpoint : -2 * v ≤ -T + 2 * Real.log T + 3 := by
    have hh : gaussianCoreRight T - 1 / 2000 - 1 < v := hGeometry.2.2
    unfold gaussianCoreRight at hh
    linarith only [hh]
  have hExp : Real.exp (-T + 2 * Real.log T + 3) = Real.exp 3 * Real.exp (-T) * T ^ (2 : ℕ) := by
    have hTwo : Real.exp (2 * Real.log T) = T ^ (2 : ℕ) := by
      rw [show 2 * Real.log T = Real.log T + Real.log T by ring, Real.exp_add, Real.exp_log hT]
      ring
    rw [Real.exp_add, Real.exp_add, hTwo]
    ring
  have hPow : (2 : ℝ) ^ b = Real.exp T := by
    rw [dyadicLogScale_exp, Nat.cast_pow, Nat.cast_ofNat]
  have hTail : 1 - Real.tanh v ≤ T ^ (3 : ℝ) / (2 : ℝ) ^ b := by
    calc
      _ ≤ 2 * Real.exp (-2 * v) := one_sub_tanh_le_twice_exp v
      _ ≤ 2 * Real.exp (-T + 2 * Real.log T + 3) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEndpoint) (by norm_num)
      _ = (2 * Real.exp 3) * (Real.exp (-T) * T ^ (2 : ℕ)) := by rw [hExp]; ring
      _ ≤ T * (Real.exp (-T) * T ^ (2 : ℕ)) := mul_le_mul_of_nonneg_right hBig (by positivity)
      _ = T ^ (3 : ℝ) / (2 : ℝ) ^ b := by
        have hThree : T ^ (3 : ℝ) = T ^ (3 : ℕ) := Real.rpow_natCast T 3
        rw [hPow, Real.exp_neg, hThree]
        ring
  intro x hx
  exact ⟨by linarith only [hTail, hx.1], hx.2⟩

end KacSecondMomentLimitSet
