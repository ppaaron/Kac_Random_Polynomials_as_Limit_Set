import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem eventually_exp_rate_gap_sub {a r D b K : ℝ} (har : a < r) (hrD : r < D) :
    ∀ᶠ T : ℝ in atTop, Real.exp (-r*T) ≤ Real.exp (-a*T-b) - K*Real.exp (-D*T) := by
  have hMain : Tendsto (fun T : ℝ => Real.exp ((r-a)*T-b)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-b)
        (tendsto_id.const_mul_atTop (sub_pos.mpr har)))
  have hError : Tendsto (fun T : ℝ => K*Real.exp (-((D-r)*T))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hrD))).const_mul K
  filter_upwards [hMain.eventually (eventually_ge_atTop (2 : ℝ)), hError.eventually (eventually_le_nhds zero_lt_one)] with T hM hE
  have hPositive : 0 < Real.exp (-r*T) := Real.exp_pos _
  have hMainId : Real.exp ((r-a)*T-b)*Real.exp (-r*T) = Real.exp (-a*T-b) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hErrorId : (K*Real.exp (-((D-r)*T)))*Real.exp (-r*T) = K*Real.exp (-D*T) := by
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  have hM' := mul_le_mul_of_nonneg_right hM hPositive.le
  have hE' := mul_le_mul_of_nonneg_right hE hPositive.le
  rw [hMainId] at hM'
  rw [hErrorId,one_mul] at hE'
  linarith

end KacSecondMomentLimitSet
