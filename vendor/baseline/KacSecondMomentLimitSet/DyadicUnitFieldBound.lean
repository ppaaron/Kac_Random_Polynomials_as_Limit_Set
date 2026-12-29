import KacSecondMomentLimitSet.GoodBlockBounds
import KacSecondMomentLimitSet.FiniteLagBandField
import KacSecondMomentLimitSet.DyadicLagBandGeometry

set_option autoImplicit false

open Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem dyadic_unit_field_bound {ξ : ℕ → ℝ} {σ H : ℝ} (hH : 0 ≤ H) (j : ℕ)
    (hPrefix : ∀ n ≤ 2^j, |∑ i ∈ range n, σ^(2^j+i)*ξ (2^j+i)| ≤ H*Real.sqrt (((2^j : ℕ) : ℝ)+1))
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) :
    ‖lagBandComplexField (signedKacCoefficients σ ξ) (2^j) (2^j-1) z‖ ≤
      (36*Real.exp 2)*H*Real.exp (-|z.re-((1/2)*Real.log 2)*(j : ℝ)|) := by
  have hPos : 0 < (2 : ℕ)^j := pow_pos (by norm_num) j
  have hOne : (1 : ℝ) ≤ ((2^j : ℕ) : ℝ) := by exact_mod_cast hPos
  have hRoot : Real.sqrt (((2^j : ℕ) : ℝ)+1) ≤ 2*Real.sqrt ((2^j : ℕ) : ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ ((2^j : ℕ) : ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ ((2^j : ℕ) : ℝ)+1 by positivity),Real.sqrt_nonneg ((2^j : ℕ) : ℝ),
      Real.sqrt_nonneg (((2^j : ℕ) : ℝ)+1)]
  have hPref : ∀ n ≤ 2^j-1, |∑ i ∈ range (n+1), signedKacCoefficients σ ξ (2^j+i)| ≤
      (2*H)*Real.sqrt ((2^j : ℕ) : ℝ) := by
    intro n hn
    have h := hPrefix (n+1) (by omega)
    have hScale := mul_le_mul_of_nonneg_left hRoot hH
    exact h.trans (by nlinarith only [hScale])
  have hBound := normalized_real_block_kernel_bound (Nat.cast_pos.mpr hPos) (show 0 ≤ 2*H by positivity)
    hPref hx hy (Or.inl (le_refl ((2^j : ℕ) : ℝ)))
  change ‖lagBandComplexField (signedKacCoefficients σ ξ) (2^j) (2^j-1) z‖ ≤ _ at hBound
  rw [dyadic_lag_log_center] at hBound
  exact hBound.trans_eq (by ring)

end KacSecondMomentLimitSet
