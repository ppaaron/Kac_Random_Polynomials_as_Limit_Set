import Mathlib

/-! Fixed-degree polynomial factors have sublinear logarithms along positive
real lengths. These lemmas keep the logarithmic majorant explicit. -/

open Filter
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_log_one_add_div_atTop :
    Tendsto (fun L : ℝ => Real.log (1+L)/L) atTop (𝓝 0) := by
  have hs : Tendsto (fun L : ℝ => L+1) atTop atTop :=
    tendsto_atTop_mono (fun L => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_id
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hs
  simpa only [Function.comp_def,pow_one,one_mul,add_neg_cancel_right,add_comm] using ht

theorem tendsto_logPolynomialCorrection (C a : ℝ) :
    Tendsto (fun L : ℝ => (Real.log (1+C)+a*Real.log (1+L))/L) atTop (𝓝 0) := by
  have hc : Tendsto (fun L : ℝ => Real.log (1+C)/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := hc.add (tendsto_log_one_add_div_atTop.const_mul a)
  simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using ht

theorem one_add_abs_le_quadratic_envelope (d C L : ℝ)
    (hL : 0 ≤ L) (hd : |d| ≤ C*(1+L)^2) :
    1+|d| ≤ (1+C)*(1+L)^2 := by
  nlinarith [sq_nonneg L]

theorem log_one_add_abs_le_quadratic_majorant (d C L : ℝ)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hd : |d| ≤ C*(1+L)^2) :
    Real.log (1+|d|) ≤ Real.log (1+C)+2*Real.log (1+L) := by
  have hh := Real.log_le_log (by positivity : 0 < 1+|d|)
    (one_add_abs_le_quadratic_envelope d C L hL hd)
  rw [Real.log_mul (by positivity : 1+C ≠ 0) (by positivity : (1+L)^2 ≠ 0),
    Real.log_pow] at hh
  norm_num at hh ⊢
  exact hh

end KacLimitSet2611
