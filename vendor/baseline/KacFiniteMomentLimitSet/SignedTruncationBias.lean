import KacFiniteMomentLimitSet.TruncationBiasBound
import KacFiniteMomentLimitSet.ComplexSectionDerivative

set_option autoImplicit false

open MeasureTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem complexNormalizedSection_square_le (a : ℕ → ℝ) (n : ℕ)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖complexNormalizedSection a n z‖ ^ 2 ≤ 16 * (∑ j ∈ range (n + 1), a j ^ 2) := by
  let c (j : ℕ) := (Complex.cosh z)⁻¹ * Complex.tanh z ^ j
  have hNorm : ‖complexNormalizedSection a n z‖ ≤
      ∑ j ∈ range (n + 1), ‖c j‖ * |a j| := by
    have hEq : complexNormalizedSection a n z =
        ∑ j ∈ range (n + 1), c j * (a j : ℂ) := by
      unfold complexNormalizedSection
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp only [c]
      ring
    rw [hEq]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have hCS := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun j => ‖c j‖) (fun j => |a j|)
  simp only [sq_abs] at hCS
  exact ((pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hCS).trans
    (mul_le_mul_of_nonneg_right (complex_kac_kernel_square_sum hx hy n)
      (sum_nonneg (fun j _ => sq_nonneg (a j))))

theorem complex_signed_sparse_truncation_bias_square_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) {σ : ℝ} (hσ : |σ| = 1)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖complexNormalizedSection (fun j => σ ^ j * sparseTailMean ν m p j) n z‖ ^ 2 ≤
      16 * ((∫ x : ℝ, |x| ^ p ∂ν) ^ 2 * (1 + 1 / (3 * tailExponent p)) * (m : ℝ) ^ (-(3 * tailExponent p))) := by
  have h := complexNormalizedSection_square_le (fun j => σ ^ j * sparseTailMean ν m p j) n hx hy
  have hSum : (∑ j ∈ range (n + 1), (σ ^ j * sparseTailMean ν m p j) ^ 2) =
      ∑ j ∈ range (n + 1), sparseTailMean ν m p j ^ 2 := by
    apply sum_congr rfl
    intro j _
    rw [mul_pow, ← sq_abs (σ ^ j), abs_pow, hσ]
    simp only [one_pow, one_mul]
  rw [hSum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sparseTailMean_square_sum_bound hm hp hM n) (by norm_num))

end KacFiniteMomentLimitSet
