import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

theorem exponential_half_sum_le (a b : ℝ) :
    Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
  have hh := convexOn_exp.2 (mem_univ a) (mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  convert hh using 1 <;> simp only [smul_eq_mul] <;> congr 1 <;> ring

theorem exponential_fourth_sum_le (a b c d : ℝ) :
    Real.exp ((a + b + c + d) / 4) ≤ (Real.exp a + Real.exp b + Real.exp c + Real.exp d) / 4 := by
  have hFirst := exponential_half_sum_le ((a + b) / 2) ((c + d) / 2)
  have h1 := exponential_half_sum_le a b
  have h2 := exponential_half_sum_le c d
  have hArg : ((a + b) / 2 + (c + d) / 2) / 2 = (a + b + c + d) / 4 := by ring
  rw [hArg] at hFirst
  linarith only [hFirst, h1, h2]

theorem random_fourth_average_exponential_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f₁ f₂ f₃ f₄ : Ω → ℝ) (M : ℝ)
    (hMeas : AEStronglyMeasurable (fun sample => (f₁ sample + f₂ sample + f₃ sample + f₄ sample) / 4) μ)
    (h₁ : Integrable (fun sample => Real.exp (f₁ sample)) μ ∧ (∫ sample, Real.exp (f₁ sample) ∂μ) ≤ M)
    (h₂ : Integrable (fun sample => Real.exp (f₂ sample)) μ ∧ (∫ sample, Real.exp (f₂ sample) ∂μ) ≤ M)
    (h₃ : Integrable (fun sample => Real.exp (f₃ sample)) μ ∧ (∫ sample, Real.exp (f₃ sample) ∂μ) ≤ M)
    (h₄ : Integrable (fun sample => Real.exp (f₄ sample)) μ ∧ (∫ sample, Real.exp (f₄ sample) ∂μ) ≤ M) :
    Integrable (fun sample => Real.exp ((f₁ sample + f₂ sample + f₃ sample + f₄ sample) / 4)) μ ∧
      (∫ sample, Real.exp ((f₁ sample + f₂ sample + f₃ sample + f₄ sample) / 4) ∂μ) ≤ M := by
  have hEnv : Integrable (fun sample =>
      (Real.exp (f₁ sample) + Real.exp (f₂ sample) + Real.exp (f₃ sample) + Real.exp (f₄ sample)) / 4) μ :=
    (((h₁.1.add h₂.1).add h₃.1).add h₄.1).div_const 4
  have hInt : Integrable (fun sample => Real.exp ((f₁ sample + f₂ sample + f₃ sample + f₄ sample) / 4)) μ :=
    hEnv.mono' (Real.continuous_exp.comp_aestronglyMeasurable hMeas)
      (ae_of_all _ (fun sample => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact exponential_fourth_sum_le _ _ _ _))
  refine ⟨hInt, (integral_mono hInt hEnv (fun _ => exponential_fourth_sum_le _ _ _ _)).trans ?_⟩
  have h12 := integral_add h₁.1 h₂.1
  have h123 := integral_add (h₁.1.add h₂.1) h₃.1
  have h1234 := integral_add ((h₁.1.add h₂.1).add h₃.1) h₄.1
  simp only [Pi.add_apply] at h12 h123 h1234
  rw [integral_div, h1234, h123, h12]
  linarith only [h₁.2, h₂.2, h₃.2, h₄.2]

end KacSecondMomentLimitSet
