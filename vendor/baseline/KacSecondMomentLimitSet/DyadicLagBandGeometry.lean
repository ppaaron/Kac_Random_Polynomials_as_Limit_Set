import KacSecondMomentLimitSet.LagBandScaleGeometry

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

def dyadicLagBandLength (k s : ℕ) : ℕ := 2^(k+s)-2^k-1

theorem dyadic_lag_band_degree {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    2^k+dyadicLagBandLength k s+1 = 2^(k+s) := by
  have hPow : 2 ≤ (2 : ℕ)^s := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hs
  have hPos : 0 < (2 : ℕ)^k := pow_pos (by norm_num) k
  have hGt : 2^k < (2 : ℕ)^(k+s) := by rw [pow_add]; nlinarith
  dsimp only [dyadicLagBandLength]
  omega

theorem dyadic_lag_band_degree_tendsto {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun k : ℕ => 2^k+dyadicLagBandLength k s+1) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop M] with k hk
  rw [dyadic_lag_band_degree hs]
  exact hk.trans ((Nat.le_add_right k s).trans (Nat.le_of_lt (k+s).lt_two_pow_self))

theorem dyadic_lag_band_gain {s : ℕ} (hs : 1 ≤ s) (k : ℕ) {R ρ L : ℝ} {z : ℂ}
    (hz : z ∈ closedRealTube ((1/2)*Real.log ((2^k : ℕ) : ℝ)+R)
      ((1/2)*Real.log ((2^k : ℕ) : ℝ)+R+L) ρ) :
    Real.sqrt ((2^k+dyadicLagBandLength k s+1 : ℕ) : ℝ)*Real.exp (-z.re) ≤
      Real.sqrt ((2^s : ℕ) : ℝ)*Real.exp (ρ-R) := by
  apply lag_band_scale_gain (pow_pos (by norm_num : 0 < (2 : ℕ)) k)
    (Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < (2 : ℕ)) s))
    (M := 2^k+dyadicLagBandLength k s+1) (by
      rw [dyadic_lag_band_degree hs,pow_add,Nat.cast_mul,mul_comm]) (le_refl _) hz

theorem dyadic_lag_log_center (k : ℕ) :
    (1/2)*Real.log ((2^k : ℕ) : ℝ) = ((1/2)*Real.log 2)*(k : ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  ring

theorem dyadic_lag_log_center_tendsto :
    Tendsto (fun k : ℕ => (1/2)*Real.log ((2^k : ℕ) : ℝ)) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < (1/2)*Real.log 2 by positivity)
  simpa only [dyadic_lag_log_center] using h

end KacSecondMomentLimitSet
