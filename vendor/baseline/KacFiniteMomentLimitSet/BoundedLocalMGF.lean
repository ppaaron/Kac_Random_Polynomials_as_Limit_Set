import KacLimitSet2611.IndependentLocalMGFTail
import KacLimitSet2611.NonconstantMagnitude

set_option autoImplicit false

/-! A local Gaussian-type exponential bound for a centered bounded
variable, with constants depending on its second moment and on |t| B. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exp_le_linear_add_quadratic_remainder (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hSum : (∑ j ∈ Finset.range 2, (x : ℂ) ^ j / (j.factorial : ℂ)) = 1 + (x : ℂ) := by
    norm_num [Finset.sum_range_succ]
  rw [hSum, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith only [(le_abs_self _).trans h]

theorem bounded_centered_local_mgf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hL : MemLp X 2 P) {B V t : ℝ}
    (hBound : ∀ᵐ ω ∂P, |X ω| ≤ B)
    (hMean : (∫ ω, X ω ∂P) = 0) (hSecond : (∫ ω, (X ω) ^ 2 ∂P) ≤ V)
    (hScale : |t| * B ≤ 1) :
    Integrable (fun ω => Real.exp (t * X ω)) P ∧
      mgf X P t ≤ Real.exp (Real.exp 1 * V * t ^ 2) := by
  have hI := hL.integrable (by norm_num)
  have hI₂ := hL.integrable_sq
  have hMajorant : Integrable (fun ω => (1 + t * X ω) + (t ^ 2 * Real.exp 1) * (X ω) ^ 2) P :=
    ((integrable_const 1).add (hI.const_mul t)).add (hI₂.const_mul _)
  have hExpInt : Integrable (fun ω => Real.exp (t * X ω)) P := by
    apply (integrable_const (Real.exp (|t| * B))).mono' (hX.const_mul t).exp.aestronglyMeasurable
    filter_upwards [hBound] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    exact (le_abs_self (t * X ω)).trans ((abs_mul _ _).trans_le h)
  have hPoint : ∀ᵐ ω ∂P, Real.exp (t * X ω) ≤ (1 + t * X ω) + (t ^ 2 * Real.exp 1) * (X ω) ^ 2 := by
    filter_upwards [hBound] with ω hω
    have hT : |t * X ω| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg t)).trans hScale
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) (sq_nonneg (t * X ω))
    exact (exp_le_linear_add_quadratic_remainder (t * X ω)).trans (by nlinarith only [h])
  refine ⟨hExpInt, ?_⟩
  calc
    _ ≤ ∫ ω, (1 + t * X ω) + (t ^ 2 * Real.exp 1) * (X ω) ^ 2 ∂P :=
      integral_mono_ae hExpInt hMajorant hPoint
    _ = 1 + (t ^ 2 * Real.exp 1) * ∫ ω, (X ω) ^ 2 ∂P := by
      have hAdd := integral_add ((integrable_const 1).add (hI.const_mul t))
        (hI₂.const_mul (t ^ 2 * Real.exp 1))
      have hLinear := integral_add (integrable_const (1 : ℝ)) (hI.const_mul t)
      simp only [Pi.add_apply] at hAdd hLinear
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hMean,
        mul_zero, add_zero] at hLinear
      rw [hAdd, hLinear, integral_const_mul]
    _ ≤ 1 + Real.exp 1 * V * t ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hSecond (show 0 ≤ t ^ 2 * Real.exp 1 by positivity)
      nlinarith only [h]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (Real.exp 1 * V * t ^ 2)]

theorem absolute_exponential_of_two_mgf_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {a A : ℝ} (ha : 0 ≤ a)
    (hPlus : Integrable (fun ω => Real.exp (a * X ω)) P ∧ mgf X P a ≤ A)
    (hMinus : Integrable (fun ω => Real.exp (-a * X ω)) P ∧ mgf X P (-a) ≤ A) :
    Integrable (fun ω => Real.exp (a * |X ω|)) P ∧ (∫ ω, Real.exp (a * |X ω|) ∂P) ≤ 2 * A := by
  have hPoint (ω : Ω) : Real.exp (a * |X ω|) ≤ Real.exp (a * X ω) + Real.exp (-a * X ω) := by
    rcases le_total 0 (X ω) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hInt : Integrable (fun ω => Real.exp (a * |X ω|)) P := by
    apply (hPlus.1.add hMinus.1).mono' (hX.abs.const_mul a).exp.aestronglyMeasurable
    exact ae_of_all _ (fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hPoint ω)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ ω, Real.exp (a * X ω) + Real.exp (-a * X ω) ∂P := integral_mono hInt (hPlus.1.add hMinus.1) hPoint
    _ = mgf X P a + mgf X P (-a) := integral_add hPlus.1 hMinus.1
    _ ≤ _ := by linarith only [hPlus.2, hMinus.2]

end KacFiniteMomentLimitSet
