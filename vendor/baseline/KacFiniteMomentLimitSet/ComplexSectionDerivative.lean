import KacFiniteMomentLimitSet.ComplexKacKernel

set_option autoImplicit false

/-! Deterministic derivative bounds for finite normalized sections on a
fixed strip. Bounded truncated residual coefficients therefore have a
finite-grid supremum estimate without an unproved analytic moment lemma. -/

open Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem complex_tanh_hasDerivAt {z : ℂ} (hC : Complex.cosh z ≠ 0) :
    HasDerivAt Complex.tanh ((Complex.cosh z)⁻¹ ^ 2) z := by
  have h := (Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) hC
  convert h using 1
  rw [← pow_two, ← pow_two, Complex.cosh_sq_sub_sinh_sq]
  simp only [one_div, inv_pow]

theorem complex_sech_hasDerivAt {z : ℂ} (hC : Complex.cosh z ≠ 0) :
    HasDerivAt (fun w => (Complex.cosh w)⁻¹) (-(Complex.cosh z)⁻¹ * Complex.tanh z) z := by
  convert (Complex.hasDerivAt_cosh z).inv hC using 1
  rw [Complex.tanh]
  field_simp

noncomputable def complexKernelDerivative (j : ℕ) (z : ℂ) : ℂ :=
  (-(Complex.cosh z)⁻¹ * Complex.tanh z) * Complex.tanh z ^ j +
    (Complex.cosh z)⁻¹ * ((j : ℂ) * Complex.tanh z ^ (j - 1) * ((Complex.cosh z)⁻¹ ^ 2))

theorem complex_kernel_hasDerivAt {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (j : ℕ) :
    HasDerivAt (fun w => (Complex.cosh w)⁻¹ * Complex.tanh w ^ j) (complexKernelDerivative j z) z :=
  (complex_sech_hasDerivAt (complex_cosh_strip_ne_zero hx hy)).mul
    ((complex_tanh_hasDerivAt (complex_cosh_strip_ne_zero hx hy)).pow j)

theorem norm_complexKernelDerivative {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (j : ℕ) :
    ‖complexKernelDerivative j z‖ ≤ 2 + 8 * (j : ℝ) := by
  have hT : ‖Complex.tanh z‖ ≤ 1 := (complex_tanh_strip_lt_one hx hy).le
  have hC : ‖(Complex.cosh z)⁻¹‖ ≤ 2 := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith only [complex_sech_strip_bound hx hy, h]
  have hJ : ‖(j : ℂ)‖ = (j : ℝ) := by simp
  unfold complexKernelDerivative
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_neg, norm_pow, hJ]
  have h₁ : (‖(Complex.cosh z)⁻¹‖ * ‖Complex.tanh z‖) * ‖Complex.tanh z‖ ^ j ≤ 2 := by
    calc
      _ ≤ (2 * 1) * 1 := mul_le_mul
        (mul_le_mul hC hT (norm_nonneg _) (by norm_num)) (pow_le_one₀ (norm_nonneg _) hT)
          (pow_nonneg (norm_nonneg _) _) (by norm_num)
      _ = 2 := by norm_num
  have h₂ : ‖(Complex.cosh z)⁻¹‖ * ((j : ℝ) * ‖Complex.tanh z‖ ^ (j - 1) * ‖(Complex.cosh z)⁻¹‖ ^ 2) ≤
      8 * (j : ℝ) := by
    calc
      _ ≤ 2 * ((j : ℝ) * 1 * 2 ^ 2) := by
        gcongr
        · exact pow_le_one₀ (norm_nonneg _) hT
      _ = _ := by ring
  exact add_le_add h₁ h₂

noncomputable def complexNormalizedSection (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹ * ∑ j ∈ range (n + 1), (a j : ℂ) * Complex.tanh z ^ j

theorem complexNormalizedSection_hasDerivAt (a : ℕ → ℝ) (n : ℕ) {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    HasDerivAt (complexNormalizedSection a n)
      (∑ j ∈ range (n + 1), (a j : ℂ) * complexKernelDerivative j z) z := by
  have h := HasDerivAt.fun_sum (u := range (n + 1))
    (fun j _ => (complex_kernel_hasDerivAt hx hy j).const_mul (a j : ℂ))
  convert h using 1
  funext w
  unfold complexNormalizedSection
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem norm_deriv_complexNormalizedSection {a : ℕ → ℝ} {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hCoeff : ∀ j ≤ n, |a j| ≤ R) {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖deriv (complexNormalizedSection a n) z‖ ≤ 10 * R * ((n : ℝ) + 1) ^ 2 := by
  rw [(complexNormalizedSection_hasDerivAt a n hx hy).deriv]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (n + 1), R * (10 * ((n : ℝ) + 1)) := by
      apply sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have hD : ‖complexKernelDerivative j z‖ ≤ 10 * ((n : ℝ) + 1) := by
        have hCast : (j : ℝ) ≤ n := Nat.cast_le.mpr hjn
        linarith only [norm_complexKernelDerivative hx hy j, hCast]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hCoeff j hjn) hD (norm_nonneg _) hR
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

theorem complexNormalizedSection_strip_lipschitz {a : ℕ → ℝ} {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hCoeff : ∀ j ≤ n, |a j| ≤ R)
    {z w : ℂ} (hz : 0 ≤ z.re ∧ |z.im| ≤ 1 / 4) (hw : 0 ≤ w.re ∧ |w.im| ≤ 1 / 4) :
    ‖complexNormalizedSection a n w - complexNormalizedSection a n z‖ ≤
      (10 * R * ((n : ℝ) + 1) ^ 2) * ‖w - z‖ := by
  let S := {z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ 1 / 4}
  have hConvex : Convex ℝ S := by
    have h := (convex_halfSpace_re_ge 0).inter
      ((convex_halfSpace_im_ge (-(1 / 4))).inter (convex_halfSpace_im_le (1 / 4)))
    simpa only [S, Set.setOf_and, abs_le] using h
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (complexNormalizedSection_hasDerivAt a n hx.1 hx.2).differentiableAt)
    (fun x hx => norm_deriv_complexNormalizedSection hR hCoeff hx.1 hx.2) hConvex hz hw

end KacFiniteMomentLimitSet
