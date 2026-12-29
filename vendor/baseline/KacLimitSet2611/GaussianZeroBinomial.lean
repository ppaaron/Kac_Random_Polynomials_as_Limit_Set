import KacLimitSet2611.GaussianZeroExponentialMoments

/-! Expectation can be exchanged with the binomial expansion of the actual
count generating function for each real tilt. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace KacLimitSet2611

private theorem hasSum_binomial_terms (n : ℕ) (w : ℝ) :
    HasSum (fun k : ℕ => w^k * (n.choose k : ℝ)) ((1+w)^n) := by
  rw [add_comm 1 w, add_pow]
  simp only [one_pow, mul_one]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hlt : n < k := by
    rw [Finset.mem_range] at hk
    omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

private theorem measurable_zero_binomial (L : ℝ) (k : ℕ) :
    Measurable (fun ω => ((gaussianIntervalZeroCount 0 L ω).choose k : ℝ)) :=
  Measurable.comp (g := fun n : ℕ => (n.choose k : ℝ))
    Measurable.of_discrete (measurable_gaussianIntervalZeroCount 0 L)

theorem integrable_gaussianZeroCount_binomial (L : ℝ) (k : ℕ) :
    Integrable (fun ω => ((gaussianIntervalZeroCount 0 L ω).choose k : ℝ))
      gaussianCoefficientMeasure := by
  apply (integrable_exp_gaussianZeroCount L (Real.log 2)).mono'
    (measurable_zero_binomial L k).aestronglyMeasurable
  filter_upwards with ω
  let n := gaussianIntervalZeroCount 0 L ω
  change ‖(n.choose k : ℝ)‖ ≤ Real.exp (Real.log 2 * (n : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_comm, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast Nat.choose_le_two_pow n k

theorem gaussianZeroCount_mgf_hasSum_binomial (L θ : ℝ) :
    HasSum (fun k : ℕ => (Real.exp θ-1)^k *
      (∫ ω, ((gaussianIntervalZeroCount 0 L ω).choose k : ℝ) ∂gaussianCoefficientMeasure))
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ) := by
  let w := Real.exp θ - 1
  let N := gaussianIntervalZeroCount 0 L
  let F (k : ℕ) (ω : ℕ → ℝ) := w^k * ((N ω).choose k : ℝ)
  have hm (k : ℕ) : AEStronglyMeasurable (F k) gaussianCoefficientMeasure :=
    (measurable_const.mul (measurable_zero_binomial L k)).aestronglyMeasurable
  have hnorm (ω : ℕ → ℝ) :
      HasSum (fun k => ‖F k ω‖) ((1+|w|)^(N ω)) := by
    have he (k : ℕ) : ‖F k ω‖ = |w|^k * ((N ω).choose k : ℝ) := by
      change ‖w^k * ((N ω).choose k : ℝ)‖ = _
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((N ω).choose k))]
    simp_rw [he]
    exact hasSum_binomial_terms (N ω) |w|
  have hdom : Integrable (fun ω => ∑' k, ‖F k ω‖) gaussianCoefficientMeasure := by
    apply (integrable_exp_gaussianZeroCount L (Real.log (1+|w|))).congr
    filter_upwards with ω
    change Real.exp (Real.log (1+|w|) * (N ω : ℝ)) = ∑' k, ‖F k ω‖
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity), (hnorm ω).tsum_eq]
  have hpoint (ω : ℕ → ℝ) :
      HasSum (fun k => F k ω) (Real.exp (θ*gaussianZeroCount L ω)) := by
    have he : 1+w = Real.exp θ := by dsimp [w]; ring
    change HasSum (fun k => w^k * ((N ω).choose k : ℝ)) (Real.exp (θ*(N ω : ℝ)))
    rw [mul_comm, Real.exp_nat_mul, ← he]
    exact hasSum_binomial_terms (N ω) w
  have h := hasSum_integral_of_dominated_convergence (fun k ω => ‖F k ω‖) hm
    (fun _ => Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall fun ω => (hnorm ω).summable) hdom
    (Eventually.of_forall hpoint)
  simpa only [F, w, N, integral_const_mul, mgf] using h

end KacLimitSet2611
