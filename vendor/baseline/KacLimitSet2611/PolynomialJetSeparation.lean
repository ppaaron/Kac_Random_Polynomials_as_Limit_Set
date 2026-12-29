import Mathlib

/-! Polynomials separate value and first-derivative functionals at any finite
set of distinct real points. Squared factors give the required double vanishing. -/

open Finset Polynomial
open scoped Polynomial

namespace KacLimitSet2611

noncomputable def squaredLagrangeFactor {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : ℝ[X] := by
  classical
  exact ∏ j ∈ univ.erase i, (X - C (x j)) ^ 2

theorem squaredLagrangeFactor_double_zero {ι : Type*} [Fintype ι] (x : ι → ℝ)
    {i j : ι} (hji : j ≠ i) :
    (squaredLagrangeFactor x i).eval (x j) = 0 ∧
      (squaredLagrangeFactor x i).derivative.eval (x j) = 0 := by
  classical
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
  unfold squaredLagrangeFactor
  rw [← mul_prod_erase (univ.erase i) (fun k => (X - C (x k)) ^ 2) hj]
  constructor
  · simp
  · rw [derivative_mul, derivative_pow]
    simp

theorem squaredLagrangeFactor_eval_ne_zero {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : Function.Injective x) (i : ι) : (squaredLagrangeFactor x i).eval (x i) ≠ 0 := by
  classical
  unfold squaredLagrangeFactor
  rw [eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hx.ne hij))

theorem polynomial_jet_annihilation_of_monomials {ι : Type*} [Fintype ι]
    (x a b : ι → ℝ)
    (h : ∀ n : ℕ, ∑ i, (a i * x i ^ n + b i * ((n : ℝ) * x i ^ (n - 1))) = 0) :
    ∀ p : ℝ[X], ∑ i, (a i * p.eval (x i) + b i * p.derivative.eval (x i)) = 0 := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    calc
      _ = (∑ i, (a i * p.eval (x i) + b i * p.derivative.eval (x i))) +
          ∑ i, (a i * q.eval (x i) + b i * q.derivative.eval (x i)) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        simp only [derivative_add, eval_add]
        ring
      _ = 0 := by rw [hp, hq, add_zero]
  | monomial n c =>
    calc
      _ = ∑ i, c * (a i * x i ^ n + b i * ((n : ℝ) * x i ^ (n - 1))) := by
        apply sum_congr rfl
        intro i _
        simp only [derivative_monomial, eval_monomial]
        ring
      _ = 0 := by rw [← mul_sum, h n, mul_zero]

theorem polynomial_jet_weights_eq_zero {ι : Type*} [Fintype ι] (x a b : ι → ℝ)
    (hx : Function.Injective x)
    (h : ∀ n : ℕ, ∑ i, (a i * x i ^ n + b i * ((n : ℝ) * x i ^ (n - 1))) = 0) :
    (∀ i, a i = 0) ∧ (∀ i, b i = 0) := by
  classical
  have hp := polynomial_jet_annihilation_of_monomials x a b h
  have hb (i : ι) : b i = 0 := by
    let p := squaredLagrangeFactor x i * (X - C (x i))
    have he : b i * (squaredLagrangeFactor x i).eval (x i) = 0 := by
      calc
        _ = ∑ j, (a j * p.eval (x j) + b j * p.derivative.eval (x j)) := by
          rw [sum_eq_single i]
          · simp [p, derivative_mul]
          · intro j _ hj
            obtain ⟨h0,h1⟩ := squaredLagrangeFactor_double_zero x hj
            simp [p, derivative_mul, h0, h1]
          · exact fun hnot => (hnot (mem_univ i)).elim
        _ = 0 := hp p
    exact (mul_eq_zero.mp he).resolve_right (squaredLagrangeFactor_eval_ne_zero x hx i)
  refine ⟨fun i => ?_, hb⟩
  have he : a i * (squaredLagrangeFactor x i).eval (x i) = 0 := by
    calc
      _ = ∑ j, (a j * (squaredLagrangeFactor x i).eval (x j) +
          b j * (squaredLagrangeFactor x i).derivative.eval (x j)) := by
        rw [sum_eq_single i]
        · simp [hb]
        · intro j _ hj
          simp [hb, (squaredLagrangeFactor_double_zero x hj).1]
        · exact fun hnot => (hnot (mem_univ i)).elim
      _ = 0 := hp _
  exact (mul_eq_zero.mp he).resolve_right (squaredLagrangeFactor_eval_ne_zero x hx i)

end KacLimitSet2611
