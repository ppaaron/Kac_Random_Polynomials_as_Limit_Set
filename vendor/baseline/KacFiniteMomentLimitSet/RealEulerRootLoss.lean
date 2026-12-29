import KacFiniteMomentLimitSet.FirstOrderRootLoss
import KacLimitSet2611.SechFeatureDeriv

set_option autoImplicit false

open Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def realTanhEulerDelete (r : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.tanh u * Real.cosh u ^ 2) * deriv f u - r * f u

noncomputable def tanhEulerIntegratingFactor (r u : ℝ) : ℝ := Real.exp (-r * Real.log (Real.tanh u))

noncomputable def tanhEulerDerivativeMultiplier (r u : ℝ) : ℝ :=
  tanhEulerIntegratingFactor r u * (Real.cosh u)⁻¹ ^ 2 / Real.tanh u

theorem tanhEulerDerivativeMultiplier_positive (r : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < tanhEulerDerivativeMultiplier r u := by
  have hy : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
  dsimp only [tanhEulerDerivativeMultiplier, tanhEulerIntegratingFactor]
  exact div_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos u)))) hy

theorem hasDerivAt_tanhEulerIntegratingFactor_mul (r : ℝ) {f : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun t => tanhEulerIntegratingFactor r t * f t)
      (tanhEulerDerivativeMultiplier r u * realTanhEulerDelete r f u) u := by
  have hy : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
  have hc := (Real.cosh_pos u).ne'
  have hFactor := (((hasDerivAt_tanh_reciprocal u).log hy.ne').const_mul (-r)).exp
  convert hFactor.mul hf.hasDerivAt using 1
  dsimp only [tanhEulerIntegratingFactor, tanhEulerDerivativeMultiplier, realTanhEulerDelete]
  field_simp
  ring

theorem real_tanh_euler_distinct_root_loss {f : ℝ → ℝ} {a b r : ℝ} (ha : 0 < a)
    (hf : ∀ u ∈ Icc a b, DifferentiableAt ℝ f u)
    (hF : {u | u ∈ Icc a b ∧ f u = 0}.Finite)
    (hG : {u | u ∈ Icc a b ∧ realTanhEulerDelete r f u = 0}.Finite) :
    {u | u ∈ Icc a b ∧ f u = 0}.ncard ≤
      {u | u ∈ Icc a b ∧ realTanhEulerDelete r f u = 0}.ncard + 1 := by
  exact first_order_distinct_root_loss hF hG
    (fun u hu => hasDerivAt_tanhEulerIntegratingFactor_mul r (ha.trans_le hu.1) (hf u hu))
    (fun u hu => (tanhEulerDerivativeMultiplier_positive r (ha.trans_le hu.1)).ne')

end KacFiniteMomentLimitSet
