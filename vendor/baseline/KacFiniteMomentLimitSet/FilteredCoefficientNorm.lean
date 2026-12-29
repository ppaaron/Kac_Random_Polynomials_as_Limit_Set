import KacFiniteMomentLimitSet.FilteredVarianceGeometry
import KacFiniteMomentLimitSet.FilteredComplexScaleGeometry
import KacFiniteMomentLimitSet.EulerTransportPolynomials

set_option autoImplicit false

open Polynomial Finset Set Metric

namespace KacFiniteMomentLimitSet

theorem scaled_polynomial_coefficient_uniform_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ[X], P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ j : ℕ, j ≤ k → |P.coeff j| * Real.cosh u ^ (2 * j + 1) ≤
        C * Real.sqrt (filteredGaussianVariance P u) := by
  obtain ⟨c, B, hc, _, hVariance⟩ := filtered_gaussian_variance_norm_equivalence k
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hc), ?_⟩
  intro P hDegree u hu j hj
  have hTerm : (P.coeff j * (Real.cosh u ^ 2) ^ j) ^ 2 ≤ filteredCoefficientNormSquare k P u := by
    exact single_le_sum (fun i _ => sq_nonneg (P.coeff i.val * (Real.cosh u ^ 2) ^ i.val))
      (mem_univ (⟨j, by omega⟩ : Fin (k + 1)))
  have hLower := (mul_le_mul_of_nonneg_left hTerm
    (mul_nonneg hc.le (sq_nonneg (Real.cosh u)))).trans (hVariance u hu P hDegree).2.1
  have hV : 0 ≤ filteredGaussianVariance P u :=
    (mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) (sq_nonneg _)).trans hLower
  have hSquare : (Real.sqrt c * (|P.coeff j| * Real.cosh u ^ (2 * j + 1))) ^ 2 =
      c * Real.cosh u ^ 2 * (P.coeff j * (Real.cosh u ^ 2) ^ j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, mul_pow, sq_abs, pow_add, pow_one, mul_pow]
    simp only [← pow_mul]
    ring
  have hSqrt : Real.sqrt c * (|P.coeff j| * Real.cosh u ^ (2 * j + 1)) ≤
      Real.sqrt (filteredGaussianVariance P u) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [hSquare, Real.sq_sqrt hV]
    exact hLower
  calc
    _ ≤ Real.sqrt (filteredGaussianVariance P u) / Real.sqrt c :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr (by simpa only [mul_comm] using hSqrt)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

theorem complex_cosh_local_scale_bound {u : ℝ} (hu : 2 ≤ u) {z : ℂ}
    (hz : ‖z - (u : ℂ)‖ ≤ 1 / 4) :
    ‖Complex.cosh z‖ ≤ (2 * Real.exp 1) * Real.cosh u := by
  obtain ⟨hRe, _, hReUpper⟩ := complex_disk_real_geometry hu hz
  have hTriangle : ‖Complex.exp z + Complex.exp (-z)‖ ≤ Real.exp z.re + Real.exp (-z.re) := by
    simpa only [Complex.norm_exp, Complex.neg_re] using norm_add_le (Complex.exp z) (Complex.exp (-z))
  have hExpNeg : Real.exp (-z.re) ≤ Real.exp z.re := Real.exp_le_exp.mpr (by linarith only [hRe])
  have hNorm : ‖Complex.cosh z‖ ≤ Real.exp z.re := by
    rw [Complex.cosh, norm_div]
    norm_num
    linarith only [hTriangle, hExpNeg]
  have hExpUpper : Real.exp z.re ≤ Real.exp 1 * Real.exp u := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hReUpper])
  have hCosh : Real.exp u ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-u)]
  exact hNorm.trans (hExpUpper.trans (by nlinarith only [mul_le_mul_of_nonneg_left hCosh (Real.exp_pos 1).le]))

theorem real_polynomial_complex_unit_disk_bound (Q : ℝ[X]) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖aeval z Q‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn Q.continuous_aeval.continuousOn
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro z hz
  exact (hB z (by simpa only [mem_closedBall, dist_zero_right] using hz)).trans (le_max_left _ _)

end KacFiniteMomentLimitSet
