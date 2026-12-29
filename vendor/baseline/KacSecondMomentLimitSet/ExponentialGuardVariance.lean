import Mathlib

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem low_logarithmic_guard {m x R : ℝ} (hm : 0 < m)
    (hGuard : (1/2)*Real.log m+R ≤ x) :
    m*Real.exp (-2*x) ≤ Real.exp (-2*R) := by
  calc
    _ = Real.exp (Real.log m-2*x) := by
      rw [show Real.log m-2*x = Real.log m+(-2*x) by ring,Real.exp_add,Real.exp_log hm]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem high_logarithmic_guard {m x R : ℝ} (hm : 0 < m)
    (hGuard : x ≤ (1/2)*Real.log m-R) :
    Real.exp (2*R) ≤ m*Real.exp (-2*x) := by
  calc
    _ ≤ Real.exp (Real.log m-2*x) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [show Real.log m-2*x = Real.log m+(-2*x) by ring,Real.exp_add,Real.exp_log hm]

theorem high_guard_exponential {m x R : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hGuard : x ≤ (1/2)*Real.log m-R) :
    Real.exp (-m*Real.exp (-2*x)/2) ≤ Real.exp (-2*R) := by
  have hQuadratic := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2*R by positivity)
  have hExp : 4*R ≤ Real.exp (2*R) := by nlinarith [sq_nonneg (R-1/2)]
  have hScale := high_logarithmic_guard hm hGuard
  exact Real.exp_le_exp.mpr (by linarith)

end KacSecondMomentLimitSet
