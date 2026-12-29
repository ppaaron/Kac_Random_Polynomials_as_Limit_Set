import Mathlib

/-! Logarithmic block windows leave a square-root margin for the
independent restart. The resulting discrepancy is smaller than any power. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianBlockMargin (K : ℕ) : ℝ := Real.sqrt (Real.log (K:ℝ))

noncomputable def gaussianBlockWindow (K : ℕ) : ℝ := Real.log (K:ℝ)-gaussianBlockMargin K

theorem tendsto_real_sqrt_atTop : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro r
  refine ⟨r^2,fun x hx => Real.le_sqrt_of_sq_le hx⟩

theorem tendsto_log_natCast_atTop : Tendsto (fun K : ℕ => Real.log (K:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_sqrt_le_small_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt x ≤ ε*x := by
  filter_upwards [eventually_ge_atTop ((1/ε)^2),eventually_gt_atTop (0:ℝ)] with x hx hx₀
  have h := mul_le_mul_of_nonneg_left hx (sq_nonneg ε)
  have he : ε^2*(1/ε)^2=1 := by field_simp [hε.ne']
  rw [he] at h
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hε.le hx₀.le,?_⟩
  calc
    _ = 1*x := (one_mul _).symm
    _ ≤ (ε^2*x)*x := mul_le_mul_of_nonneg_right h hx₀.le
    _ = _ := by ring

theorem eventually_gaussianBlockMargin_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, gaussianBlockMargin K ≤ ε*Real.log (K:ℝ) :=
  tendsto_log_natCast_atTop.eventually (eventually_sqrt_le_small_mul hε)

theorem tendsto_gaussianBlockMargin_atTop : Tendsto gaussianBlockMargin atTop atTop :=
  tendsto_real_sqrt_atTop.comp tendsto_log_natCast_atTop

theorem tendsto_gaussianBlockWindow_atTop : Tendsto gaussianBlockWindow atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁ := fun K : ℕ => (1/2:ℝ)*Real.log (K:ℝ))
  · filter_upwards [eventually_gaussianBlockMargin_le_mul (by norm_num : 0 < (1/2:ℝ))] with K hK
    change _ ≤ Real.log (K:ℝ)-gaussianBlockMargin K
    linarith
  · exact tendsto_log_natCast_atTop.const_mul_atTop (by norm_num)

theorem eventually_gaussian_restart_error_le_power (C : ℝ) (hC : 0 ≤ C) (R : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      C*(1+x^2)*Real.exp (-Real.exp (Real.sqrt x)/3) ≤ Real.exp (-R*x) := by
  have hratio := (Real.tendsto_exp_div_pow_atTop 2).comp tendsto_real_sqrt_atTop
  have hE := hratio.eventually (eventually_ge_atTop (3*(R+1)))
  have hP : Tendsto (fun x : ℝ => C*(1+x^2)*Real.exp (-x)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)).const_mul C
    simpa only [Function.comp_def,zero_add,mul_zero,add_mul,one_mul,mul_assoc] using h
  filter_upwards [eventually_gt_atTop (0:ℝ),hE,(tendsto_order.mp hP).2 1 zero_lt_one] with x hx he hp
  change 3*(R+1) ≤ Real.exp (Real.sqrt x)/(Real.sqrt x)^2 at he
  rw [Real.sq_sqrt hx.le] at he
  have hq : -Real.exp (Real.sqrt x)/3 ≤ -(R+1)*x := by
    have h := (le_div_iff₀ hx).mp he
    linarith
  calc
    _ ≤ C*(1+x^2)*Real.exp (-(R+1)*x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
    _ = (C*(1+x^2)*Real.exp (-x))*Real.exp (-R*x) := by
      rw [mul_assoc (C*(1+x^2)),←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.le (Real.exp_pos _).le

theorem eventually_gaussianBlock_restart_error_le_power (C : ℝ) (hC : 0 ≤ C) (R : ℝ) :
    ∀ᶠ K : ℕ in atTop,
      C*(1+(Real.log (K:ℝ))^2)*Real.exp (-Real.exp (gaussianBlockMargin K)/3) ≤
        Real.exp (-R*Real.log (K:ℝ)) :=
  tendsto_log_natCast_atTop.eventually (eventually_gaussian_restart_error_le_power C hC R)

end KacLimitSet2611
