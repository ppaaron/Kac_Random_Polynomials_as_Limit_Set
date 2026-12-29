import KacLimitSet2611.KacOriginDeterministicBound

set_option autoImplicit false

open Polynomial Set Finset Metric KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem normalized_compact_polynomial_root_count
    {ξ : ℕ → ℝ} {n : ℕ} {M r R : ℝ}
    (hξ : ξ 0 = 1) (hM : 0 < M) (hr : 0 < r) (hrR : r < R)
    (hNorm : ∀ z : ℂ, z ∈ Metric.sphere 0 R → ‖kacComplexEval ξ n z‖ ≤ M) :
    (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ Real.log M / (-Real.log (r / R)) := by
  classical
  have hRpos : 0 < R := hr.trans hrR
  have hP := kacPolynomial_ne_zero_of_constant (ξ := ξ) (by rw [hξ]; norm_num) n
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP]
  let S := {x | x ∈ Ioc 0 r ∧ kacEval ξ n x = 0}
  have hS : S.Finite := (Polynomial.finite_setOf_isRoot hP).subset
    (fun x hx => (kacPolynomial_eval ξ n x).trans hx.2)
  change (S.ncard : ℝ) ≤ _
  let f := kacComplexEval ξ n
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall 0 R) := by
    intro z _
    exact Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))
  let L := hS.toFinset.sort (· ≤ ·)
  have hL : ∀ x ∈ L, x ∈ Icc 0 r ∧ f (x : ℂ) = 0 := by
    intro x hx
    have h := hS.mem_toFinset.mp ((Finset.mem_sort _).mp hx)
    exact ⟨⟨h.1.1.le, h.1.2⟩, by simp only [f, kacComplexEval_ofReal, h.2, Complex.ofReal_zero]⟩
  have h := analytic_disk_real_zero_list_bound hr.le hrR ha hNorm (hS.toFinset.sort_nodup _) hL ⟨le_rfl, hr.le⟩
  have hLen : L.length = S.ncard := by simp [L, Set.ncard_eq_toFinset_card S hS]
  have hZero : ‖f ((0 : ℝ) : ℂ)‖ = 1 := by
    have he : kacEval ξ n 0 = 1 := by
      unfold kacEval
      rw [Finset.sum_eq_single 0]
      · simp [hξ]
      · intro j _ hj
        simp [zero_pow (Nat.pos_of_ne_zero hj).ne']
      · simp
    simp only [f, kacComplexEval_ofReal, he, Complex.ofReal_one, norm_one]
  rw [hLen, hZero] at h
  have hRatio : 0 < r / R := div_pos hr hRpos
  have hRatioOne : r / R < 1 := (div_lt_one hRpos).mpr hrR
  have hLog := Real.log_le_log zero_lt_one h
  rw [Real.log_one, Real.log_mul hM.ne' (pow_ne_zero _ hRatio.ne'), Real.log_pow] at hLog
  exact (le_div_iff₀ (neg_pos.mpr (Real.log_neg hRatio hRatioOne))).mpr (by linarith only [hLog])

end KacFiniteMomentLimitSet
