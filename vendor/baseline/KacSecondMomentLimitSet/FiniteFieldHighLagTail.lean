import KacSecondMomentLimitSet.FiniteIidKacField
import KacSecondMomentLimitSet.CoreUnitAnnulusScales

set_option autoImplicit false

open Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem high_lag_core_exponent {T ρ : ℝ} (hT : 0 < T) {z : ℂ}
    (hx : z.re ≤ gaussianCoreRight T+ρ) {m : ℕ} (hm : Real.exp T ≤ (m : ℝ)) :
    Real.exp (-2*ρ)*T^2 ≤ (m : ℝ)*Real.exp (-2*z.re) := by
  have hExp : Real.exp (2*Real.log T-2*ρ) ≤ Real.exp (T-2*z.re) := by
    apply Real.exp_le_exp.mpr
    dsimp only [gaussianCoreRight] at hx
    linarith only [hx]
  have hLeft : Real.exp (2*Real.log T-2*ρ) = Real.exp (-2*ρ)*T^2 := by
    rw [show 2*Real.log T-2*ρ = -2*ρ+(Real.log T+Real.log T) by ring,
      Real.exp_add,Real.exp_add,Real.exp_log hT]
    ring
  have hRight : Real.exp (T-2*z.re) = Real.exp T*Real.exp (-2*z.re) := by
    rw [show T-2*z.re = T+(-2*z.re) by ring,Real.exp_add]
  rw [hLeft,hRight] at hExp
  exact hExp.trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)

theorem finite_field_high_lag_tail (J : Finset ℕ) {ξ : ℕ → ℝ} {σ H T ρ : ℝ}
    (hσ : |σ| = 1) (hH : 0 ≤ H) (hT : 0 < T)
    (hIndex : ∀ j ∈ J, Real.exp T ≤ (j : ℝ)) (hCoeff : ∀ j ∈ J, |ξ j| ≤ H)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) (hRight : z.re ≤ gaussianCoreRight T+ρ) :
    ‖finiteIidKacField J σ ξ z‖ ≤
      (J.card : ℝ)*(2*H)*Real.exp (-(Real.exp (-2*ρ)/4)*T^2) := by
  calc
    _ ≤ ∑ j ∈ J, ‖((Complex.cosh z)⁻¹*Complex.tanh z^j)*((σ^j*ξ j : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, (2*H)*Real.exp (-(Real.exp (-2*ρ)/4)*T^2) := by
      apply sum_le_sum
      intro j hj
      have hKernel := complex_kac_kernel_decay hx hy j
      have hExp : Real.exp (-(j : ℝ)*Real.exp (-2*z.re)/4) ≤ Real.exp (-(Real.exp (-2*ρ)/4)*T^2) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [high_lag_core_exponent hT hRight (hIndex j hj)]
      have hSech : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx])
      have hK : ‖(Complex.cosh z)⁻¹*Complex.tanh z^j‖ ≤ 2*Real.exp (-(Real.exp (-2*ρ)/4)*T^2) :=
        hKernel.trans (by nlinarith only [mul_le_mul hSech hExp (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1)])
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,hσ,one_pow,one_mul]
      have h := mul_le_mul hK (hCoeff j hj) (abs_nonneg _) (by positivity)
      nlinarith only [h]
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end KacSecondMomentLimitSet
