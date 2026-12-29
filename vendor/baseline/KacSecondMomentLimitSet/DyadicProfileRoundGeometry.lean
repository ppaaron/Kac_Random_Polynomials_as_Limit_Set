import KacSecondMomentLimitSet.ProfileRoundGapBudget
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem dyadic_profile_round_scale_succ (j : ℕ) :
    dyadicLogScale (j+1) = dyadicLogScale j+Real.log 2 := by
  simp only [dyadicLogScale_eq]
  push_cast
  ring

theorem dyadic_profile_round_degree {j n : ℕ} (hn : n ∈ Finset.Ico (3*2^j) (4*2^j)) :
    n ∈ Finset.Ico (2^(j+1)) (2*2^(j+1)) := by
  rw [pow_succ]
  have h := Finset.mem_Ico.mp hn
  apply Finset.mem_Ico.mpr
  omega

theorem dyadic_profile_round_log_bounds {j n : ℕ} (hn : n ∈ Finset.Ico (3*2^j) (4*2^j)) :
    dyadicLogScale j ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ dyadicLogScale j+Real.log 4 := by
  have hK : 0 < (2 : ℕ)^j := pow_pos (by norm_num) j
  have h := Finset.mem_Ico.mp hn
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hKR : (0 : ℝ) < ((2^j : ℕ) : ℝ) := Nat.cast_pos.mpr hK
  constructor
  · exact Real.log_le_log hKR (Nat.cast_le.mpr (by omega))
  · have hUp : (n : ℝ) ≤ (4 : ℝ)*((2^j : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4*2^j)
    have hLog := Real.log_le_log hnPos hUp
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hKR.ne',add_comm] at hLog
    exact hLog

theorem second_moment_core_cell_count_positive :
    ∀ᶠ T : ℝ in atTop, 0 < secondMomentCoreCellCount T := by
  filter_upwards [secondMomentCoreCellCount_div_tendsto.eventually
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1/2)),eventually_gt_atTop (0 : ℝ)] with T hN hT
  have h : 0*T < (secondMomentCoreCellCount T : ℝ) := (lt_div_iff₀ hT).mp hN
  exact Nat.cast_pos.mp (by simpa only [zero_mul] using h)

end KacSecondMomentLimitSet
