import KacFiniteMomentLimitSet.GeometricMomentPolynomial
import KacFiniteMomentLimitSet.FactorialMomentPositivity

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def geometricMomentForm (N : ℕ) (τ : ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, v i * v j * (geometricMomentPolynomial (i.val + j.val)).eval τ

theorem geometricMomentForm_at_zero (N : ℕ) (v : Fin N → ℝ) :
    geometricMomentForm N 0 v = ∑ i : Fin N, ∑ j : Fin N, v i * v j * ((i.val + j.val).factorial : ℝ) := by
  simp only [geometricMomentForm, geometricMomentPolynomial_at_zero]

theorem geometricMomentForm_continuous (N : ℕ) :
    Continuous (fun x : ℝ × (Fin N → ℝ) => geometricMomentForm N x.1 x.2) := by
  unfold geometricMomentForm
  fun_prop

theorem geometricMomentForm_homogeneous (N : ℕ) (τ c : ℝ) (v : Fin N → ℝ) :
    geometricMomentForm N τ (fun i => c * v i) = c ^ 2 * geometricMomentForm N τ v := by
  unfold geometricMomentForm
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem geometricMomentPolynomial_weighted_sum (k : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1) :
    (geometricMomentPolynomial k).eval τ = τ * (∑' n : ℕ, (τ * (n : ℝ)) ^ k * (1 - τ) ^ n) := by
  rw [geometricMomentPolynomial_scaled_sum k hτ hτ₁]
  simp_rw [mul_pow, mul_assoc]
  rw [tsum_mul_left, pow_succ]
  ring

set_option maxHeartbeats 1000000 in
theorem geometricMomentForm_series (N : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1) (v : Fin N → ℝ) :
    Summable (fun n : ℕ => (∑ i : Fin N, v i * (τ * (n : ℝ)) ^ i.val) ^ 2 * (1 - τ) ^ n) ∧
    geometricMomentForm N τ v = τ * (∑' n : ℕ, (∑ i : Fin N, v i * (τ * (n : ℝ)) ^ i.val) ^ 2 * (1 - τ) ^ n) := by
  let T (i j : Fin N) (n : ℕ) : ℝ := v i * v j * ((τ * (n : ℝ)) ^ (i.val + j.val) * (1 - τ) ^ n)
  have hSum (i j : Fin N) : Summable (T i j) := by
    have hNorm : ‖1 - τ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hτ₁)]; linarith only [hτ]
    have h := (summable_pow_mul_geometric_of_norm_lt_one (i.val + j.val) hNorm).mul_left
      (v i * v j * τ ^ (i.val + j.val))
    convert h using 1
    funext n
    dsimp only [T]
    rw [mul_pow]
    ring
  have hPoint (n : ℕ) : (∑ i : Fin N, v i * (τ * (n : ℝ)) ^ i.val) ^ 2 * (1 - τ) ^ n =
      ∑ i : Fin N, ∑ j : Fin N, T i j n := by
    rw [pow_two, sum_mul, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    dsimp only [T]
    rw [pow_add]
    ring
  have hFinite : Summable (fun n : ℕ => ∑ i : Fin N, ∑ j : Fin N, T i j n) :=
    summable_sum (fun i _ => summable_sum (fun j _ => hSum i j))
  have hFubini : (∑' n : ℕ, (∑ i : Fin N, v i * (τ * (n : ℝ)) ^ i.val) ^ 2 * (1 - τ) ^ n) =
      ∑ i : Fin N, ∑ j : Fin N, ∑' n : ℕ, T i j n := by
    simp_rw [hPoint]
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hSum i j))]
    apply sum_congr rfl
    intro i _
    exact Summable.tsum_finsetSum (fun j _ => hSum i j)
  refine ⟨hFinite.congr (fun n => (hPoint n).symm), ?_⟩
  have hMoment (i j : Fin N) : v i * v j * (geometricMomentPolynomial (i.val + j.val)).eval τ =
      τ * (∑' n : ℕ, T i j n) := by
    rw [geometricMomentPolynomial_weighted_sum _ hτ hτ₁]
    dsimp only [T]
    rw [tsum_mul_left]
    ring
  unfold geometricMomentForm
  simp_rw [hMoment]
  rw [hFubini]
  simp only [mul_sum]

theorem polynomial_power_sum_nonzero (N : ℕ) (v : Fin N → ℝ) (hv : v ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) : ∃ n : ℕ, (∑ i : Fin N, v i * (τ * (n : ℝ)) ^ i.val) ≠ 0 := by
  classical
  by_contra! hAll
  have hP : Polynomial.ofFn N v ≠ 0 := by
    intro h
    apply hv
    apply Polynomial.injective_ofFn N
    simpa only [map_zero] using h
  apply hP
  have hInjective : Function.Injective (fun i : Fin N => τ * (i.val : ℝ)) := by
    intro i j h
    have hReal := mul_left_cancel₀ hτ h
    apply Fin.ext
    exact_mod_cast hReal
  have hValues (i : Fin N) : (Polynomial.ofFn N v).eval (τ * (i.val : ℝ)) = 0 := by
    rw [Polynomial.ofFn_eq_sum_monomial]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    exact hAll i.val
  rw [Lagrange.eq_interpolate hInjective.injOn
    (show (Polynomial.ofFn N v).degree < (univ : Finset (Fin N)).card by simpa only [card_univ, Fintype.card_fin] using Polynomial.ofFn_degree_lt v)]
  simp only [Lagrange.interpolate_apply, hValues, map_zero, zero_mul, sum_const_zero]

theorem geometricMomentForm_strict_positive (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ₁ : τ < 1)
    (v : Fin N → ℝ) (hv : v ≠ 0) : 0 < geometricMomentForm N τ v := by
  rcases eq_or_lt_of_le hτ with hZero | hPositive
  · rw [← hZero, geometricMomentForm_at_zero]
    exact factorial_moment_strict_positive N v hv
  · obtain ⟨hSum, hForm⟩ := geometricMomentForm_series N hPositive hτ₁ v
    obtain ⟨n, hn⟩ := polynomial_power_sum_nonzero N v hv hPositive.ne'
    rw [hForm]
    apply mul_pos hPositive
    exact hSum.tsum_pos (fun m => mul_nonneg (sq_nonneg _) (pow_nonneg (sub_pos.mpr hτ₁).le _)) n
      (mul_pos (sq_pos_of_ne_zero hn) (pow_pos (sub_pos.mpr hτ₁) _))

end KacFiniteMomentLimitSet
