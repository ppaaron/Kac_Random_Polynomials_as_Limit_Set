import Mathlib

set_option autoImplicit false

/-! Summability of stretched exponential block errors, including powers
strictly below one. The comparison is with the summable inverse-square tail. -/

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem summable_stretched_exponential {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ a)) := by
  have hLimit : Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hNat := hLimit.comp tendsto_natCast_atTop_atTop
  have hs := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hNat.eventually (eventually_le_nhds (show 0 < c / 2 by positivity))] with n hn hLog
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hPower := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ a)).mp hLog
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  conv_rhs => rw [Real.rpow_def_of_pos hn₀]
  exact Real.exp_le_exp.mpr (by linarith only [hPower])

theorem summable_exp_neg_sqrt_nat {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * Real.sqrt (n : ℝ))) := by
  simpa only [Real.sqrt_eq_rpow] using summable_stretched_exponential (by norm_num : (0 : ℝ) < 1 / 2) hc

end KacFiniteMomentLimitSet
