import KacSecondMomentLimitSet.DyadicIntervalFieldLeakage
import KacSecondMomentLimitSet.DyadicTiledPrefixEnvelope
import KacSecondMomentLimitSet.DyadicLagCoordinates

set_option autoImplicit false

open Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem profile_band_other_field_bound {k S B : ℕ} (hS : 1 ≤ S) (i : Fin B)
    {ξ : ℕ → ℝ} {σ H R L ρ : ℝ} (hH : 0 ≤ H)
    (hBase : 2 ≤ ((1/2)*Real.log 2)*(k : ℝ)+R) (hρ : ρ ≤ 1/4)
    (hWidth : 2*R+L ≤ ((1/2)*Real.log 2)*(S : ℝ))
    (hPrefix : ∀ j ∈ Finset.Ico k (k+S*B), ∀ n ≤ 2^j,
      |∑ l ∈ range n, σ^(2^j+l)*ξ (2^j+l)| ≤ H*Real.sqrt (((2^j : ℕ) : ℝ)+1))
    {z : ℂ} (hz : z ∈ closedRealTube (((1/2)*Real.log 2)*(k+S*i.val : ℕ)+R)
      (((1/2)*Real.log 2)*(k+S*i.val : ℕ)+R+L) ρ) :
    ‖lagBandIntervalField (signedKacCoefficients σ ξ) (2^k) (profileBandLagStart k S B) z-
      lagBandComplexField (signedKacCoefficients σ ξ) (profileBandLagStart k S i.val)
        (dyadicLagBandLength (k+S*i.val) S) z‖ ≤
      (72*Real.exp 2)*H*(1+2/((1/2)*Real.log 2))*Real.exp (-(R-ρ)) := by
  have hi := i.isLt
  have h₁ : k ≤ k+S*i.val := Nat.le_add_right _ _
  have h₂ : k+S*i.val ≤ k+S*(i.val+1) := by nlinarith
  have h₃ : k+S*(i.val+1) ≤ k+S*B := by nlinarith
  have hCoords := closed_real_tube_coordinate_bounds hz
  have hNonneg : 0 ≤ ((1/2)*Real.log 2)*(S*i.val : ℕ) := by positivity
  have hCore : 2 ≤ ((1/2)*Real.log 2)*(k+S*i.val : ℕ)+R := by
    push_cast at *
    nlinarith only [hBase,hNonneg]
  have hStrip := lag_band_tube_strip hCore hρ hz
  have hLeft : ((1/2)*Real.log 2)*(k+S*i.val : ℕ)+(R-ρ) ≤ z.re := by linarith only [hCoords.1]
  have hRight : z.re ≤ ((1/2)*Real.log 2)*(k+S*(i.val+1) : ℕ)-(R-ρ) := by
    have hWidth' := hWidth
    push_cast at *
    nlinarith only [hCoords.2.1,hWidth']
  have hBound := dyadic_other_interval_field_bound h₁ h₂ h₃ hH hPrefix hStrip.1 hStrip.2 hLeft hRight
  have hPow₁ : (2 : ℕ)^k ≤ 2^(k+S*i.val) := pow_le_pow_right₀ (by norm_num) h₁
  have hPow₂ : (2 : ℕ)^(k+S*i.val) ≤ 2^(k+S*(i.val+1)) := pow_le_pow_right₀ (by norm_num) h₂
  have hPow₃ : (2 : ℕ)^(k+S*(i.val+1)) ≤ 2^(k+S*B) := pow_le_pow_right₀ (by norm_num) h₃
  have hSplit := lag_band_interval_field_add (signedKacCoefficients σ ξ) hPow₁ (hPow₂.trans hPow₃) z
  have hSplit' := lag_band_interval_field_add (signedKacCoefficients σ ξ) hPow₂ hPow₃ z
  have hBand : lagBandComplexField (signedKacCoefficients σ ξ) (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S) z =
      lagBandIntervalField (signedKacCoefficients σ ξ) (2^(k+S*i.val)) (2^(k+S*(i.val+1))) z := by
    rw [lag_band_field_eq_interval_field]
    dsimp only [profileBandLagStart]
    rw [dyadic_lag_band_degree hS]
    congr 2
    ring
  rw [hBand]
  dsimp only [profileBandLagStart]
  rw [hSplit,hSplit']
  convert hBound using 1
  congr 1
  ring

end KacSecondMomentLimitSet
