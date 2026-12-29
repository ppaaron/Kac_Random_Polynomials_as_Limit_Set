import KacLimitSet2611.KacBadCellProbabilityRate
import KacLimitSet2611.GaussianShortCellStretchedTail

/-! The local root cap times the bad-cell count is negligible at logarithmic
scale once the latter satisfies every positive one-quarter-power bound. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem eventually_mainRootThreshold_le_log_rpow :
    ∀ᶠ n : ℕ in atTop, (gaussianMainCellRootThreshold n:ℝ) ≤
      3*(Real.log (n:ℝ))^((3:ℝ)/4) := by
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (2:ℕ)] with n hn h₂
  let T := Real.log (n:ℝ)
  let L := Real.log ((n:ℝ)+1)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have hT : 0 ≤ T := zero_le_one.trans hn
  have ht := Real.one_le_rpow (show 1 ≤ T from hn) (by norm_num : (0:ℝ)≤3/4)
  have hceil : (gaussianMainCellRootThreshold n:ℝ) < L^((3:ℝ)/4)+1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hL _)
  have h := Real.rpow_le_rpow hL (log_degree_succ_le_two_log h₂) (by norm_num : (0:ℝ)≤3/4)
  change L^((3:ℝ)/4) ≤ (2*T)^((3:ℝ)/4) at h
  rw [Real.mul_rpow (by norm_num) hT] at h
  have h3 : (2:ℝ)^((3:ℝ)/4) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (3/4:ℝ)≤1)
  have hh := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hT ((3:ℝ)/4))
  linarith only [hceil,h,hh,ht]

theorem tendsto_div_log_zero_of_main_count_bounds {f : ℕ → ℝ}
    (h : ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, |f n| ≤
      1+2*(gaussianMainCellRootThreshold n:ℝ)*(64*(kacMainBadCellThreshold (1/((j:ℝ)+1)) n:ℝ))) :
    Tendsto (fun n => f n / Real.log (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < ε/1536 by positivity)
  let τ := 1/((j:ℝ)+1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hj' : τ < ε/1536 := by simpa only [τ,Nat.cast_add,Nat.cast_one] using hj
  have hQ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_log_natCast_atTop
  filter_upwards [h j,eventually_mainRootThreshold_le_log_rpow,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (4/ε)),
    hQ.eventually (eventually_ge_atTop (1536/ε))] with n hn hh hL hE hq
  let T := Real.log (n:ℝ)
  let Q := T^((1:ℝ)/4)
  let U := T^((3:ℝ)/4)
  let q := gaussianMainCellRootThreshold n
  let k := kacMainBadCellThreshold τ n
  have hT : 0 < T := zero_lt_one.trans_le hL
  have hQ₀ : 0 ≤ Q := Real.rpow_nonneg hT.le _
  have hU₀ : 0 ≤ U := Real.rpow_nonneg hT.le _
  have hUQ : U*Q=T := by
    unfold U Q
    rw [←Real.rpow_add hT,show (3:ℝ)/4+1/4=1 by norm_num,Real.rpow_one]
  have hq₁ : (q:ℝ) ≤ 3*U := hh
  have hk : (k:ℝ) ≤ τ*Q+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hτ.le hQ₀)).le
  have h₁ : 1 ≤ ε*T/4 := by
    have h' := (div_le_iff₀ hε).mp hE
    nlinarith only [h']
  have h₂ : 384*U ≤ ε*T/4 := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hq) hU₀
    change U*1536 ≤ U*(Q*ε) at h
    rw [←mul_assoc,hUQ] at h
    nlinarith only [h]
  have h₃ : 384*τ*T ≤ ε*T/4 := by
    have h := mul_le_mul_of_nonneg_right hj'.le hT.le
    nlinarith only [h]
  have hbound : |f n| ≤ 1+384*τ*T+384*U := by
    calc
      _ ≤ 1+2*(q:ℝ)*(64*(k:ℝ)) := hn
      _ ≤ 1+2*(3*U)*(64*(τ*Q+1)) := by gcongr
      _ = _ := by
        calc
          _ = 1+384*τ*(U*Q)+384*U := by ring
          _ = _ := by rw [hUQ]
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hT]
  exact (div_lt_iff₀ hT).mpr (by nlinarith only [hbound,h₁,h₂,h₃,mul_pos hε hT])

end KacLimitSet2611
