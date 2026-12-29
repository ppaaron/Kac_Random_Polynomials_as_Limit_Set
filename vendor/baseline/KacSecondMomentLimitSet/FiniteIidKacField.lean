import KacSecondMomentLimitSet.IidComplexFormSecondMoment
import KacFiniteMomentLimitSet.ComplexKacKernel

set_option autoImplicit false

open MeasureTheory Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def finiteIidKacField (J : Finset ℕ) (σ : ℝ) (ξ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ J, ((Complex.cosh z)⁻¹*Complex.tanh z^j)*((σ^j*ξ j : ℝ) : ℂ)

theorem finite_iid_kac_field_analytic (J : Finset ℕ) (σ : ℝ) (ξ : ℕ → ℝ) {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) : AnalyticAt ℂ (finiteIidKacField J σ ξ) z := by
  have h := Finset.analyticAt_sum J
    (fun j hj => (complex_kac_kernel_analytic hx hy j).mul
      (analyticAt_const (v := ((σ^j*ξ j : ℝ) : ℂ))))
  convert h using 1
  funext w
  simp only [finiteIidKacField,Finset.sum_apply,Pi.mul_apply]

theorem finite_iid_kac_field_second_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (J : Finset ℕ) {σ : ℝ} (hσ : |σ| = 1) (z : ℂ) :
    Integrable (fun ξ : ℕ → ℝ => ‖finiteIidKacField J σ ξ z‖^2) (iidCoefficientMeasure ν) ∧
      (∫ ξ, ‖finiteIidKacField J σ ξ z‖^2 ∂iidCoefficientMeasure ν) =
        ∑ j ∈ J, ‖(Complex.cosh z)⁻¹*Complex.tanh z^j‖^2 := by
  let a (j : ℕ) : ℂ := ((Complex.cosh z)⁻¹*Complex.tanh z^j)*(σ^j : ℝ)
  have hFun : (fun ξ : ℕ → ℝ => finiteIidKacField J σ ξ z) =
      (fun ξ => ∑ j ∈ J, a j*(ξ j : ℂ)) := by
    funext ξ
    apply sum_congr rfl
    intro j hj
    simp only [a,Complex.ofReal_mul,mul_assoc]
  have hNorm (j : ℕ) : ‖a j‖^2 = ‖(Complex.cosh z)⁻¹*Complex.tanh z^j‖^2 := by
    simp only [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,hσ,one_pow,mul_one]
  have h := iid_finite_complex_form_second_moment hM hMean hSecond a J
  have hPoint (ξ : ℕ → ℝ) : finiteIidKacField J σ ξ z = ∑ j ∈ J, a j*(ξ j : ℂ) := congrFun hFun ξ
  simpa only [←hPoint,hNorm] using h

end KacSecondMomentLimitSet
