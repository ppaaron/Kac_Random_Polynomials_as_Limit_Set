import KacFiniteMomentLimitSet.FilteredGaussianProcess
import KacLimitSet2611.SechFeatureDeriv

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Set Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def polynomialTanhDerivativeWeight (P : ℝ[X]) (n : ℕ) (u : ℝ) : ℝ :=
  P.eval (n : ℝ) * ((n : ℝ) * Real.tanh u ^ (n - 1)) * ((Real.cosh u)⁻¹ ^ 2)

theorem hasDerivAt_polynomialTanhWeight (P : ℝ[X]) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x => P.eval (n : ℝ) * Real.tanh x ^ n)
      (polynomialTanhDerivativeWeight P n u) u := by
  convert ((hasDerivAt_tanh_reciprocal u).pow n).const_mul (P.eval (n : ℝ)) using 1
  dsimp only [polynomialTanhDerivativeWeight]
  ring

theorem summable_polynomial_derivative_majorant (P : ℝ[X]) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => |P.eval (n : ℝ)| * (n : ℝ) * r ^ (n - 1)) := by
  have h := (summable_abs_polynomial_geometric_div (P * X)
    (by rw [abs_of_pos hr]; exact hr₁) r)
  apply h.congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [eval_mul, eval_X, Nat.cast_zero, mul_zero, zero_mul, zero_div, abs_zero]
  · have hn₁ : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
    have hnAbs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    simp only [eval_mul, eval_X, abs_div, abs_mul, abs_pow, hnAbs, abs_of_pos hr]
    have hPower : r ^ n = r ^ (n - 1) * r := by
      conv_lhs => rw [← hn₁, pow_succ]
    rw [hPower]
    field_simp

theorem polynomialTanhDerivativeWeight_norm_bound (P : ℝ[X]) {u r : ℝ}
    (hr : 0 ≤ r) (hTanh : |Real.tanh u| ≤ r) (n : ℕ) :
    ‖polynomialTanhDerivativeWeight P n u‖ ≤ |P.eval (n : ℝ)| * (n : ℝ) * r ^ (n - 1) := by
  have hCosh : 0 < (Real.cosh u)⁻¹ := inv_pos.mpr (Real.cosh_pos u)
  have hCosh₁ : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
  have hτ : (Real.cosh u)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hCosh.le hCosh₁
  have hnAbs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  simp only [polynomialTanhDerivativeWeight, norm_mul, norm_pow, Real.norm_eq_abs, hnAbs, abs_of_pos hCosh]
  apply (mul_le_of_le_one_right (by positivity) hτ).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hTanh _)
    (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg n))

noncomputable def polynomialGaussianSeriesL2 (P : ℝ[X]) (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  gaussianWeightedSeriesL2 (fun n => P.eval (n : ℝ) * Real.tanh u ^ n)

noncomputable def polynomialGaussianDerivativeL2 (P : ℝ[X]) (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  gaussianWeightedSeriesL2 (fun n => polynomialTanhDerivativeWeight P n u)

theorem polynomialTanhDerivativeWeight_absolute_summable (P : ℝ[X]) (u : ℝ) :
    Summable (fun n => |polynomialTanhDerivativeWeight P n u|) := by
  let r : ℝ := (|Real.tanh u| + 1) / 2
  have hr : 0 < r := by dsimp only [r]; linarith only [abs_nonneg (Real.tanh u)]
  have hr₁ : r < 1 := by dsimp only [r]; linarith only [Real.abs_tanh_lt_one u]
  have hTanh : |Real.tanh u| ≤ r := by dsimp only [r]; linarith only [Real.abs_tanh_lt_one u]
  exact (summable_polynomial_derivative_majorant P hr hr₁).of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => by simpa only [Real.norm_eq_abs] using polynomialTanhDerivativeWeight_norm_bound P hr.le hTanh n)

theorem hasDerivAt_polynomialGaussianSeriesL2 (P : ℝ[X]) (u : ℝ) :
    HasDerivAt (polynomialGaussianSeriesL2 P) (polynomialGaussianDerivativeL2 P u) u := by
  let r : ℝ := (|Real.tanh u| + 1) / 2
  have hr : 0 < r := by dsimp only [r]; linarith only [abs_nonneg (Real.tanh u)]
  have hr₁ : r < 1 := by dsimp only [r]; linarith only [Real.abs_tanh_lt_one u]
  have hTanh : |Real.tanh u| < r := by dsimp only [r]; linarith only [Real.abs_tanh_lt_one u]
  have hContinuous : Continuous Real.tanh := by
    rw [show Real.tanh = (fun v => Real.sinh v / Real.cosh v) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun v => (Real.cosh_pos v).ne')
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp (isOpen_lt hContinuous.abs continuous_const) u hTanh
  unfold polynomialGaussianSeriesL2 polynomialGaussianDerivativeL2 gaussianWeightedSeriesL2
  apply hasDerivAt_tsum_of_isPreconnected (y₀ := u) (y := u)
    (g := fun (n : ℕ) x => (P.eval (n : ℝ) * Real.tanh x ^ n) • gaussianCoefficientL2 n)
    (g' := fun (n : ℕ) x => polynomialTanhDerivativeWeight P n x • gaussianCoefficientL2 n)
    (summable_polynomial_derivative_majorant P hr hr₁) Metric.isOpen_ball (convex_ball u δ).isPreconnected
  · intro n x _
    exact (hasDerivAt_polynomialTanhWeight P n x).smul_const _
  · intro n x hx
    rw [norm_smul, gaussianCoefficientL2_orthonormal.norm_eq_one, mul_one]
    exact polynomialTanhDerivativeWeight_norm_bound P hr.le (hBall hx).le n
  · exact Metric.mem_ball_self hδ
  · exact gaussianWeightedSeriesL2_summable (summable_abs_polynomial_geometric P (Real.abs_tanh_lt_one u))
  · exact Metric.mem_ball_self hδ

theorem polynomialGaussianSeriesL2_variance (P : ℝ[X]) (u : ℝ) :
    variance (polynomialGaussianSeriesL2 P u) gaussianCoefficientMeasure = filteredGaussianVariance P u := by
  rw [polynomialGaussianSeriesL2, gaussianWeightedSeriesL2_variance (summable_abs_polynomial_geometric P (Real.abs_tanh_lt_one u))]
  apply tsum_congr
  intro n
  rw [mul_pow]
  congr 1
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]

end KacFiniteMomentLimitSet
