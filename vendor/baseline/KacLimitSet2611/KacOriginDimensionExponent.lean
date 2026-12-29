import Mathlib

/-! The small dimension fraction used in the origin comparison absorbs
the logarithmic and quadratic losses in the inverse bound. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem exists_fraction_with_log_and_square_loss_le {C K γ ηmax : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) (hη : 0 < ηmax) :
    ∃ η > (0:ℝ), η≤ηmax ∧ η*Real.log (C/η)+K*η^2≤γ := by
  have hlog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hc : Tendsto (fun x : ℝ => Real.log C/x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (Real.log C)
  have hcl : Tendsto (fun x : ℝ => Real.log (C*x)/x) atTop (𝓝 0) := by
    have h := hc.add hlog
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.log_mul hC.ne' hx.ne',add_div]
  have hq : Tendsto (fun x : ℝ => K*(x⁻¹)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using
      (tendsto_inv_atTop_zero.pow 2).const_mul K
  have hl := hcl.add hq
  rw [zero_add] at hl
  have he : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ ηmax⁻¹ ≤ x ∧
      Real.log (C*x)/x+K*(x⁻¹)^2≤γ :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop ηmax⁻¹).and
      (hl.eventually (eventually_le_nhds hγ)))
  obtain ⟨x,hx,hxm,ht⟩ := he.exists
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  refine ⟨x⁻¹,inv_pos.mpr hx₀,?_,?_⟩
  · have h := inv_le_inv₀ hx₀ (inv_pos.mpr hη)
    simpa only [inv_inv] using h.mpr hxm
  · rw [div_inv_eq_mul,mul_comm (x⁻¹),←div_eq_mul_inv]
    exact ht

theorem div_exp_pow_le_nat_factorial {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)/Real.exp 1)^n≤(n.factorial:ℝ) := by
  have hn₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 1 ≤ Real.sqrt (2*Real.pi*(n:ℝ)) := by
    rw [←Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_left hn₀ (show 0 ≤ 2*Real.pi by positivity)
    linarith only [h,Real.pi_gt_three]
  exact (le_mul_of_one_le_left (by positivity) hp).trans (Stirling.le_factorial_stirling n)

end KacLimitSet2611
