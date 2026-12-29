import KacFiniteMomentLimitSet.ComplexKernelMoments
import KacFiniteMomentLimitSet.PowerMomentTruncation

set_option autoImplicit false

/-! The deterministic bias in (B.61) has a square-summable coefficient
bound. Complex kernel square sums give the full bias estimate directly. -/

open MeasureTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def sparseTailMean (ν : Measure ℝ) (m : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ∫ x : ℝ in {x | sparseCutoff m p j < |x|}, x ∂ν

theorem sparseTailMean_square_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (j : ℕ) :
    sparseTailMean ν m p j ^ 2 ≤ (∫ x : ℝ, |x| ^ p ∂ν) ^ 2 *
      ((m : ℝ) + j) ^ (-(1 + 3 * tailExponent p)) := by
  have h := abs_integral_tail_le (sparseCutoff_pos hm p j) (by linarith only [hp] : 1 ≤ p) hM
  have hSq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hSq
  have hBase : 0 < (m : ℝ) + j := by positivity
  have hExponent : 2 / (p + 2) * (1 - p) + 2 / (p + 2) * (1 - p) = -(1 + 3 * tailExponent p) := by
    have hD : p + 2 ≠ 0 := by linarith only [hp]
    unfold tailExponent
    field_simp
    ring
  have hPower : (sparseCutoff m p j ^ (1 - p)) ^ 2 = ((m : ℝ) + j) ^ (-(1 + 3 * tailExponent p)) := by
    rw [sparseCutoff, ← Real.rpow_mul hBase.le, pow_two, ← Real.rpow_add hBase, hExponent]
  change sparseTailMean ν m p j ^ 2 ≤ _ at hSq
  rw [hPower] at hSq
  simpa only [mul_comm] using hSq

theorem sparseTailMean_square_sum_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    (∑ j ∈ range (n + 1), sparseTailMean ν m p j ^ 2) ≤
      (∫ x : ℝ, |x| ^ p ∂ν) ^ 2 * (1 + 1 / (3 * tailExponent p)) * (m : ℝ) ^ (-(3 * tailExponent p)) := by
  calc
    _ ≤ ∑ j ∈ range (n + 1), (∫ x : ℝ, |x| ^ p ∂ν) ^ 2 * ((m : ℝ) + j) ^ (-(1 + 3 * tailExponent p)) :=
      sum_le_sum (fun j _ => sparseTailMean_square_bound hm hp hM j)
    _ = (∫ x : ℝ, |x| ^ p ∂ν) ^ 2 * (∑ j ∈ range (n + 1), ((m : ℝ) + j) ^ (-(1 + 3 * tailExponent p))) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (finite_power_tail_le
        (mul_pos (by norm_num : (0 : ℝ) < 3) (tailExponent_pos hp)) hm (n + 1)) (sq_nonneg (∫ x : ℝ, |x| ^ p ∂ν))
      nlinarith only [h]

theorem complex_sparse_truncation_bias_square_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖(Complex.cosh z)⁻¹ * (∑ j ∈ range (n + 1), (sparseTailMean ν m p j : ℂ) * Complex.tanh z ^ j)‖ ^ 2 ≤
      16 * ((∫ x : ℝ, |x| ^ p ∂ν) ^ 2 * (1 + 1 / (3 * tailExponent p)) * (m : ℝ) ^ (-(3 * tailExponent p))) := by
  let c (j : ℕ) := (Complex.cosh z)⁻¹ * Complex.tanh z ^ j
  have hNorm : ‖(Complex.cosh z)⁻¹ * (∑ j ∈ range (n + 1), (sparseTailMean ν m p j : ℂ) * Complex.tanh z ^ j)‖ ≤
      ∑ j ∈ range (n + 1), ‖c j‖ * |sparseTailMean ν m p j| := by
    have hEq : (Complex.cosh z)⁻¹ * (∑ j ∈ range (n + 1), (sparseTailMean ν m p j : ℂ) * Complex.tanh z ^ j) =
        ∑ j ∈ range (n + 1), c j * (sparseTailMean ν m p j : ℂ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp only [c]
      ring
    rw [hEq]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hCS := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun j => ‖c j‖) (fun j => |sparseTailMean ν m p j|)
  simp only [sq_abs] at hCS
  exact (hSq.trans hCS).trans (mul_le_mul (complex_kac_kernel_square_sum hx hy n)
    (sparseTailMean_square_sum_bound hm hp hM n) (sum_nonneg (fun j _ => sq_nonneg _)) (by norm_num))

end KacFiniteMomentLimitSet
