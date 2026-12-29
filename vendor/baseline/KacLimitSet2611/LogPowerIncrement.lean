import Mathlib

/-! Scalar estimates for the radial potential of the reflected walk. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def logPowerIncrement (a c x : ℝ) : ℝ :=
  Real.log x+c*(1-x^(-a))

theorem contDiffAt_logPowerIncrement (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 3 (logPowerIncrement a c) x :=
  (Real.contDiffAt_log.mpr hx.ne').add
    (contDiffAt_const.mul (contDiffAt_const.sub (Real.contDiffAt_rpow_const_of_ne hx.ne')))

theorem iteratedDeriv_one_logPowerIncrement (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 1 (logPowerIncrement a c) x =
      x^(-1:ℝ)+(c*a)*x^(-a-1) := by
  rw [iteratedDeriv_one]
  have hl : HasDerivAt Real.log (x^(-1:ℝ)) x := by
    rw [Real.rpow_neg hx.le,Real.rpow_one]
    exact Real.hasDerivAt_log hx.ne'
  have hp := Real.hasDerivAt_rpow_const (x:=x) (p:=-a) (Or.inl hx.ne')
  have hd := hl.add (((hasDerivAt_const x (1:ℝ)).sub hp).const_mul c)
  change HasDerivAt (logPowerIncrement a c) (x^(-1:ℝ)+c*(0-(-a)*x^(-a-1))) x at hd
  rw [hd.deriv]
  ring

theorem iteratedDeriv_two_logPowerIncrement (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (logPowerIncrement a c) x =
      -(x^(-2:ℝ)+(c*a*(a+1))*x^(-a-2)) := by
  have h₁ := Real.hasDerivAt_rpow_const (x:=x) (p:=(-1:ℝ)) (Or.inl hx.ne')
  have h₂ := Real.hasDerivAt_rpow_const (x:=x) (p:=-a-1) (Or.inl hx.ne')
  have h := (h₁.add (h₂.const_mul (c*a))).congr_of_eventuallyEq
    (show iteratedDeriv 1 (logPowerIncrement a c) =ᶠ[𝓝 x] (fun y : ℝ =>
      y^(-1:ℝ)+(c*a)*y^(-a-1)) from by
        filter_upwards [lt_mem_nhds hx] with y hy using iteratedDeriv_one_logPowerIncrement a c hy)
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,h.deriv]
  rw [show (-1:ℝ)-1 = -2 by ring,show -a-1-1 = -a-2 by ring]
  ring

theorem iteratedDeriv_three_logPowerIncrement (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 (logPowerIncrement a c) x =
      2*x^(-3:ℝ)+(c*a*(a+1)*(a+2))*x^(-a-3) := by
  have h₁ := Real.hasDerivAt_rpow_const (x:=x) (p:=(-2:ℝ)) (Or.inl hx.ne')
  have h₂ := Real.hasDerivAt_rpow_const (x:=x) (p:=-a-2) (Or.inl hx.ne')
  have h := ((h₁.add (h₂.const_mul (c*a*(a+1)))).neg).congr_of_eventuallyEq
    (show iteratedDeriv 2 (logPowerIncrement a c) =ᶠ[𝓝 x] (fun y : ℝ =>
      -(y^(-2:ℝ)+(c*a*(a+1))*y^(-a-2))) from by
        filter_upwards [lt_mem_nhds hx] with y hy using iteratedDeriv_two_logPowerIncrement a c hy)
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,h.deriv]
  rw [show (-2:ℝ)-1 = -3 by ring,show -a-2-1 = -a-3 by ring]
  ring

theorem logPowerIncrement_le_linear {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 < x) :
    logPowerIncrement a c x ≤ (1+c*a)*(x-1) := by
  have hl := Real.log_le_sub_one_of_pos hx
  have hr : 1-x^(-a) ≤ a*(x-1) := by
    rw [Real.rpow_def_of_pos hx]
    have he := Real.add_one_le_exp (Real.log x*(-a))
    have hl' := mul_le_mul_of_nonneg_left hl ha
    linarith only [he,hl']
  have h := add_le_add hl (mul_le_mul_of_nonneg_left hr hc)
  exact h.trans_eq (by ring)

end KacLimitSet2611

