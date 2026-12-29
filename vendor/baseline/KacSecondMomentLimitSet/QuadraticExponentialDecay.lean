import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem quadratic_exponential_decay {a : ℝ} (ha : 0 < a) (b C : ℝ) :
    Tendsto (fun T : ℝ => C*Real.exp (b*T-a*T^2)) atTop (𝓝 0) := by
  have hNeg : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hBase : Tendsto (fun T : ℝ => Real.exp (b*T-a*T^2)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => (Real.exp_pos _).le)) _ hNeg
    filter_upwards [eventually_ge_atTop ((b+1)/a),eventually_ge_atTop (0 : ℝ)] with T hT hT₀
    apply Real.exp_le_exp.mpr
    have hMul := (div_le_iff₀ ha).mp hT
    nlinarith only [mul_nonneg hT₀ (show 0 ≤ a*T-(b+1) by linarith only [hMul])]
  simpa only [mul_zero] using hBase.const_mul C

end KacSecondMomentLimitSet
