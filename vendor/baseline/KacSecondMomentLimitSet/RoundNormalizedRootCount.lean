import KacSecondMomentLimitSet.DyadicProfileRoundGeometry

set_option autoImplicit false

open KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem normalized_root_count_near_round_target {ξ : ℕ → ℝ} {j n : ℕ} {a target E ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) (hT : 0 < dyadicLogScale j)
    (hn : n ∈ Finset.Ico (3*2^j) (4*2^j))
    (hRaw : |(realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ)-target| ≤ E)
    (hBudget : E+|target-a*dyadicLogScale j|+a*Real.log 4 < ε*dyadicLogScale j) :
    |normalizedRootCount ξ {x | 1 < |x|} n-a| < ε := by
  have hLogs := dyadic_profile_round_log_bounds hn
  have hLog : 0 < Real.log (n : ℝ) := hT.trans_le hLogs.1
  let x : ℝ := realRootCount (kacPolynomial ξ n) {x | 1 < |x|}
  have hLogErr : |a*dyadicLogScale j-a*Real.log (n : ℝ)| ≤ a*Real.log 4 := by
    rw [←mul_sub,abs_mul,abs_of_nonneg ha,abs_of_nonpos (by linarith only [hLogs.1])]
    have h := mul_le_mul_of_nonneg_left (show -(dyadicLogScale j-Real.log (n : ℝ)) ≤ Real.log 4 by linarith only [hLogs.2]) ha
    exact h
  have hTri : |x-a*Real.log (n : ℝ)| ≤ E+|target-a*dyadicLogScale j|+a*Real.log 4 := by
    have h₁ := abs_sub_le x target (a*Real.log (n : ℝ))
    have h₂ := abs_sub_le target (a*dyadicLogScale j) (a*Real.log (n : ℝ))
    linarith only [h₁,h₂,hRaw,hLogErr]
  have hNumerator : |x-a*Real.log (n : ℝ)| < ε*Real.log (n : ℝ) :=
    (hTri.trans_lt hBudget).trans_le (mul_le_mul_of_nonneg_left hLogs.1 hε.le)
  have hIdentity : x/Real.log (n : ℝ)-a = (x-a*Real.log (n : ℝ))/Real.log (n : ℝ) := by field_simp
  change |x/Real.log (n : ℝ)-a| < ε
  rw [hIdentity,abs_div,abs_of_pos hLog]
  exact (div_lt_iff₀ hLog).mpr hNumerator

end KacSecondMomentLimitSet
