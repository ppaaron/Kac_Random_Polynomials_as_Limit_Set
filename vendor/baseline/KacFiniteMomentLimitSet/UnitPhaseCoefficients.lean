import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KacFiniteMomentLimitSet

def phaseCoefficientArray {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℕ → ℝ) (i : ℕ) (ω : Ω) : ℝ := α i * X i ω

theorem phaseCoefficientArray_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (α : ℕ → ℝ) (i : ℕ) :
    Measurable (phaseCoefficientArray X α i) := (hX i).const_mul _

theorem phaseCoefficientArray_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hInd : iIndepFun X P) (α : ℕ → ℝ) : iIndepFun (phaseCoefficientArray X α) P :=
  hInd.comp (fun i x => α i * x) (fun _ => measurable_const.mul measurable_id)

theorem phaseCoefficientArray_abs {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℕ → ℝ)
    (hα : ∀ i, |α i| = 1) (i : ℕ) (ω : Ω) : |phaseCoefficientArray X α i ω| = |X i ω| := by
  rw [phaseCoefficientArray, abs_mul, hα, one_mul]

theorem phaseCoefficientArray_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (α : ℕ → ℝ) (i : ℕ) :
    (∫ ω, phaseCoefficientArray X α i ω ∂P) = 0 := by
  change (∫ ω, α i * X i ω ∂P) = 0
  rw [integral_const_mul, hMean, mul_zero]

theorem phaseCoefficientArray_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (α : ℕ → ℝ) (hα : ∀ i, |α i| = 1) (i : ℕ) :
    (∫ ω, phaseCoefficientArray X α i ω ^ 2 ∂P) = ∫ ω, X i ω ^ 2 ∂P := by
  have hSq : (α i) ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  simp only [phaseCoefficientArray, mul_pow, hSq, one_mul]

end KacFiniteMomentLimitSet
