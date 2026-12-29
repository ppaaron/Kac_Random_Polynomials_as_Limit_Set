import KacLimitSet2611.WienerHopfDeterminantPositive

/-! Polynomial approximation of the divided logarithm gives an error weighted by x.
This controls sums over eigenvalues by trace, independently of matrix dimension. -/

open Set Finset Polynomial
open scoped Topology

namespace KacLimitSet2611

noncomputable def logDividedDifference (q : ℝ) : ℝ → ℝ :=
  Function.update (fun x => Real.log (1+q*x)/x) 0 q

theorem logDividedDifference_zero (q : ℝ) : logDividedDifference q 0 = q := by
  simp [logDividedDifference]

theorem logDividedDifference_of_ne (q x : ℝ) (hx : x ≠ 0) :
    logDividedDifference q x = Real.log (1+q*x)/x :=
  Function.update_of_ne hx _ _

theorem continuousAt_logDividedDifference_zero (q : ℝ) :
    ContinuousAt (logDividedDifference q) 0 := by
  have hd : HasDerivAt (fun x : ℝ => 1+q*x) q 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul q).const_add 1 using 1; simp
  have hh := hd.log (by norm_num : 1+q*(0 : ℝ) ≠ 0)
  simp only [mul_zero, add_zero, div_one] at hh
  simpa only [logDividedDifference, mul_zero, add_zero, Real.log_one, sub_zero] using hh.continuousAt_div

theorem continuousOn_logDividedDifference (q : ℝ) (hq : -1 < q) :
    ContinuousOn (logDividedDifference q) (Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    exact (continuousAt_logDividedDifference_zero q).continuousWithinAt
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_update_of_ne hx0).mpr
    exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).log
      (one_add_mul_pos_of_unit_interval q x hq hx).ne').div continuousAt_id hx0

theorem mul_logDividedDifference (q x : ℝ) :
    x*logDividedDifference q x = Real.log (1+q*x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [logDividedDifference_of_ne q x hx]
    field_simp

theorem exists_polynomial_log_weighted_approx (q : ℝ) (hq : -1 < q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1, |Real.log (1+q*x)-x*p.eval x| ≤ ε*x := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (logDividedDifference q)
    (continuousOn_logDividedDifference q hq) ε hε
  refine ⟨p, fun x hx => ?_⟩
  calc
    _ = x*|p.eval x-logDividedDifference q x| := by
      rw [← mul_logDividedDifference q x, ← mul_sub, abs_mul, abs_of_nonneg hx.1, abs_sub_comm]
    _ ≤ x*ε := mul_le_mul_of_nonneg_left (hp x hx).le hx.1
    _ = _ := mul_comm _ _

theorem polynomial_mul_eval_eq_sum (p : ℝ[X]) (x : ℝ) :
    x*p.eval x = ∑ n ∈ p.support, p.coeff n*x^(n+1) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [pow_succ]
  ring

theorem sum_log_polynomial_error {ι : Type*} [Fintype ι]
    (q ε : ℝ) (p : ℝ[X]) (x : ι → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, |Real.log (1+q*t)-t*p.eval t| ≤ ε*t) :
    |(∑ i, Real.log (1+q*x i))-(∑ n ∈ p.support, p.coeff n*(∑ i, x i^(n+1)))| ≤
      ε*(∑ i, x i) := by
  have he : (∑ n ∈ p.support, p.coeff n*(∑ i, x i^(n+1))) = ∑ i, x i*p.eval (x i) := by
    simp_rw [polynomial_mul_eval_eq_sum, mul_sum]
    rw [sum_comm]
  rw [he, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |Real.log (1+q*x i)-x i*p.eval (x i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε*x i := sum_le_sum (fun i _ => hp (x i) (hx i))
    _ = _ := (mul_sum _ _ _).symm

end KacLimitSet2611
