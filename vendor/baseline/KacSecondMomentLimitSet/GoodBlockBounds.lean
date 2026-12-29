import KacSecondMomentLimitSet.RealBlockTaylor
import KacSecondMomentLimitSet.CompressionTailDecay

set_option autoImplicit false

open Polynomial Finset Set KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem normalized_real_block_kernel_bound {a : ℕ → ℝ} {l n : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A)
    (hPrefix : ∀ k ≤ n, |∑ j ∈ range (k + 1), a j| ≤ A * Real.sqrt m)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4)
    (hSupport : m ≤ (l : ℝ) ∨ (1 / 2) * Real.log m ≤ z.re) :
    ‖(Complex.cosh z)⁻¹ * (realShiftedBlockPolynomial a l n).eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
      (18 * Real.exp 2) * A * Real.exp (-|z.re - (1 / 2) * Real.log m|) := by
  rcases hSupport with hLow | hDeep
  · refine (real_block_shallow_abel_bound hm hA hLow hPrefix hx hy).trans ?_
    have hh := mul_le_mul_of_nonneg_left (exponential_block_kernel_bound ((1 / 2) * Real.log m - z.re))
      (show 0 ≤ 18 * A by positivity)
    rw [abs_sub_comm ((1 / 2) * Real.log m) z.re] at hh
    exact hh.trans_eq (by ring)
  · rw [Polynomial.eval₂_eq_eval_map, realShiftedBlockPolynomial_map]
    have hh := shifted_block_sech_decay (l := l) (show 0 ≤ A * Real.sqrt m by positivity)
      (complex_prefix_bound_of_real hPrefix) hx hy
    have hExp : Real.exp (-(l : ℝ) * Real.exp (-2 * z.re) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg l)) (Real.exp_pos _).le) (by norm_num))
    have hBase : 0 ≤ 18 * (A * Real.sqrt m) * Real.exp (-z.re) := by positivity
    refine hh.trans ((mul_le_mul_of_nonneg_left hExp hBase).trans ?_)
    rw [mul_one]
    have hScale : 18 * (A * Real.sqrt m) * Real.exp (-z.re) =
        18 * A * Real.exp (-|z.re - (1 / 2) * Real.log m|) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hDeep)]
      calc
        _ = 18 * A * (Real.sqrt m * Real.exp (-z.re)) := by ring
        _ = _ := by rw [block_sqrt_exponential_scale hm z.re]
    rw [hScale]
    have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hMul := mul_le_mul_of_nonneg_right he
      (show 0 ≤ 18 * A * Real.exp (-|z.re - (1 / 2) * Real.log m|) by positivity)
    nlinarith only [hMul]

theorem finite_good_block_uniform_bound {ι : Type*} (B : Finset ι)
    (a : ι → ℕ → ℝ) (l n : ι → ℕ) (m A : ι → ℝ) {ε Λ : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ i ∈ B, 0 < m i) (hA : ∀ i ∈ B, 0 ≤ A i)
    (hSmall : ∀ i ∈ B, A i ≤ ε)
    (hPrefix : ∀ i ∈ B, ∀ k ≤ n i, |∑ j ∈ range (k + 1), a i j| ≤ A i * Real.sqrt (m i))
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4)
    (hSupport : ∀ i ∈ B, m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) ≤ z.re)
    (hLattice : (∑ i ∈ B, Real.exp (-|z.re - (1 / 2) * Real.log (m i)|)) ≤ Λ) :
    ‖∑ i ∈ B, (Complex.cosh z)⁻¹ *
      (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
      (18 * Real.exp 2) * ε * Λ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ B, (18 * Real.exp 2) * ε * Real.exp (-|z.re - (1 / 2) * Real.log (m i)|) := by
      apply sum_le_sum
      intro i hi
      refine (normalized_real_block_kernel_bound (hm i hi) (hA i hi) (hPrefix i hi) hx hy (hSupport i hi)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSmall i hi) (by positivity)) (Real.exp_pos _).le
    _ = ((18 * Real.exp 2) * ε) * (∑ i ∈ B, Real.exp (-|z.re - (1 / 2) * Real.log (m i)|)) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hLattice (by positivity)

end KacSecondMomentLimitSet
