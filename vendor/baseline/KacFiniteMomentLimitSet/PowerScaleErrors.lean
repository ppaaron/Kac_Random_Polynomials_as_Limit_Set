import KacFiniteMomentLimitSet.SparseBlockParameters

set_option autoImplicit false

/-! Every fixed power saving in the effective coefficient scale dominates
the stretched-exponential comparison tolerance. The estimates are uniform
over all admissible slowly growing block parameters q. -/

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_uniform_power_scale_error {κ α c : ℝ} (hκ : 0 < κ)
    (hκα : κ < α) (hc : 0 < c) (C D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℝ, 0 < m → T ^ α ≤ Real.log m →
      T ^ C * m ^ (-c) ≤ Real.exp (-D * T ^ κ) := by
  have hα : 0 < α := hκ.trans hκα
  have hRatio : Tendsto (fun T : ℝ => T ^ κ / T ^ α) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr hκα)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [← Real.rpow_sub hT]
    congr 1
    ring
  have hLog : Tendsto (fun T : ℝ => Real.log T / T ^ α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hSmall : Tendsto (fun T : ℝ => D * (T ^ κ / T ^ α) + C * (Real.log T / T ^ α)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hRatio.const_mul D).add (hLog.const_mul C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSmall.eventually (eventually_le_nhds hc)] with T hT₁ hBound
  intro m hm hScale
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  have hPow : 0 < T ^ α := Real.rpow_pos_of_pos hT _
  have hMain : D * T ^ κ + C * Real.log T ≤ c * T ^ α := by
    have h := mul_le_mul_of_nonneg_right hBound hPow.le
    have hEq : (D * (T ^ κ / T ^ α) + C * (Real.log T / T ^ α)) * T ^ α =
        D * T ^ κ + C * Real.log T := by field_simp [hPow.ne']
    rwa [hEq] at h
  rw [Real.rpow_def_of_pos hT, Real.rpow_def_of_pos hm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hMul := mul_le_mul_of_nonneg_left hScale hc.le
  nlinarith only [hMain, hMul]

theorem sparseBlockScale_log_power_lower {T q b : ℝ} (hT : 0 < T) (hq : 0 < q)
    (hqb : q ≤ T ^ b) : T ^ (1 - b) ≤ Real.log (sparseBlockScale T q : ℝ) := by
  have hProd : T ^ (1 - b) * q ≤ T := by
    calc
      _ ≤ T ^ (1 - b) * T ^ b := mul_le_mul_of_nonneg_left hqb (Real.rpow_nonneg hT.le _)
      _ = T := by rw [← Real.rpow_add hT]; simp
  exact ((le_div_iff₀ hq).mpr hProd).trans (sparseBlockScale_log_lower T q)

theorem sparseBlockScale_uniform_stretched_error {κ c : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hc : 0 < c) (C D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      T ^ C * (sparseBlockScale T q : ℝ) ^ (-c) ≤ Real.exp (-D * T ^ κ) := by
  have hα : κ < (1 + κ) / 2 := by linarith
  filter_upwards [eventually_uniform_power_scale_error hκ hα hc C D,
    eventually_ge_atTop (1 : ℝ)] with T hUniform hT
  intro q hq hqSmall
  apply hUniform (sparseBlockScale T q) (Nat.cast_pos.mpr (sparseBlockScale_pos T q))
  have h := sparseBlockScale_log_power_lower (zero_lt_one.trans_le hT) hq hqSmall
  simpa only [show 1 - (1 - κ) / 2 = (1 + κ) / 2 by ring] using h

end KacFiniteMomentLimitSet
