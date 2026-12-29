import KacFiniteMomentLimitSet.PolynomialGeometricNorm
import KacLimitSet2611.GaussianPairIntensityDecay

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def filteredGaussianVariance (P : ℝ[X]) (u : ℝ) : ℝ :=
  ∑' n : ℕ, P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n

noncomputable def filteredCoefficientNormSquare (k : ℕ) (P : ℝ[X]) (u : ℝ) : ℝ :=
  ∑ i : Fin (k + 1), (P.coeff i.val * (Real.cosh u ^ 2) ^ i.val) ^ 2

set_option maxHeartbeats 800000 in
theorem filtered_gaussian_variance_norm_equivalence (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : ℝ, 2 ≤ u → ∀ P : ℝ[X], P.natDegree ≤ k →
      Summable (fun n : ℕ => P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n) ∧
      c * (Real.cosh u ^ 2) * filteredCoefficientNormSquare k P u ≤ filteredGaussianVariance P u ∧
      filteredGaussianVariance P u ≤ C * (Real.cosh u ^ 2) * filteredCoefficientNormSquare k P u := by
  obtain ⟨c, C, hc, hC, hNorm⟩ := polynomial_geometric_square_norm k
  refine ⟨c, C, hc, hC, ?_⟩
  intro u hu P hDegree
  let m := Real.cosh u ^ 2
  let τ := m⁻¹
  have hm : 0 < m := sq_pos_of_pos (Real.cosh_pos u)
  have hτ : 0 < τ := inv_pos.mpr hm
  have hCosh : 3 / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith only [Real.add_one_le_exp u, Real.exp_pos (-u), hu]
  have hτ₁ : τ ≤ 1 / 2 := by
    dsimp only [τ]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hm).mpr
    dsimp only [m]
    nlinarith only [hCosh]
  have hSech : (Real.cosh u)⁻¹ ^ 2 = τ := by dsimp only [τ, m]; rw [inv_pow]
  have hTanh : Real.tanh u ^ 2 = 1 - τ := by
    have h := KacLimitSet2611.tanh_sq_add_sech_sq u
    rw [hSech] at h
    linarith only [h]
  have hCoefficient (i : Fin (k + 1)) : P.coeff i.val / τ ^ i.val = P.coeff i.val * (Real.cosh u ^ 2) ^ i.val := by
    dsimp only [τ, m]
    rw [inv_pow, div_inv_eq_mul]
  obtain ⟨hSum, hLower, hUpper⟩ := hNorm τ hτ hτ₁ P hDegree
  simp_rw [← hTanh, hCoefficient] at hSum hLower hUpper
  change c * filteredCoefficientNormSquare k P u ≤ τ * filteredGaussianVariance P u at hLower
  change τ * filteredGaussianVariance P u ≤ C * filteredCoefficientNormSquare k P u at hUpper
  have hL := mul_le_mul_of_nonneg_left hLower hm.le
  have hU := mul_le_mul_of_nonneg_left hUpper hm.le
  have hCancel : m * (τ * filteredGaussianVariance P u) = filteredGaussianVariance P u := by
    rw [← mul_assoc]
    dsimp only [τ]
    rw [mul_inv_cancel₀ hm.ne', one_mul]
  rw [hCancel] at hL hU
  exact ⟨hSum, by nlinarith only [hL], by nlinarith only [hU]⟩

theorem filteredCoefficientNormSquare_positive (k : ℕ) {P : ℝ[X]} (hP : P ≠ 0)
    (hDegree : P.natDegree ≤ k) (u : ℝ) : 0 < filteredCoefficientNormSquare k P u := by
  classical
  have hCoefficients : ∃ i : Fin (k + 1), P.coeff i.val ≠ 0 := by
    by_contra! h
    apply hP
    ext n
    rw [coeff_zero]
    by_cases hn : n < k + 1
    · exact h ⟨n, hn⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨i, hi⟩ := hCoefficients
  apply sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨i, mem_univ _, ?_⟩
  exact sq_pos_of_ne_zero (mul_ne_zero hi (pow_ne_zero _ (pow_ne_zero _ (Real.cosh_pos u).ne')))

theorem filteredGaussianVariance_positive {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    0 < filteredGaussianVariance P u := by
  obtain ⟨c, C, hc, _, hNorm⟩ := filtered_gaussian_variance_norm_equivalence P.natDegree
  have hLower := (hNorm u hu P le_rfl).2.1
  exact (mul_pos (mul_pos hc (sq_pos_of_pos (Real.cosh_pos u)))
    (filteredCoefficientNormSquare_positive P.natDegree hP le_rfl u)).trans_le hLower

end KacFiniteMomentLimitSet
