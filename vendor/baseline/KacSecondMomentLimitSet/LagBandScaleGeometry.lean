import KacSecondMomentLimitSet.CompressionTubeSides
import KacSecondMomentLimitSet.NormalizedBlockTaylor

set_option autoImplicit false

open KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem lag_band_scale_gain {m M : ℕ} (hm : 0 < m) {q a b R ρ : ℝ} (hq : 0 < q)
    (hRatio : (M : ℝ) ≤ q*(m : ℝ)) (hLeft : (1/2)*Real.log (m : ℝ)+R ≤ a)
    {z : ℂ} (hz : z ∈ closedRealTube a b ρ) :
    Real.sqrt (M : ℝ)*Real.exp (-z.re) ≤ Real.sqrt q*Real.exp (ρ-R) := by
  have hGeometry := closed_real_tube_coordinate_bounds hz
  have hSqrt := Real.sqrt_le_sqrt hRatio
  rw [Real.sqrt_mul hq.le] at hSqrt
  calc
    _ ≤ (Real.sqrt q*Real.sqrt (m : ℝ))*Real.exp (-z.re) :=
      mul_le_mul_of_nonneg_right hSqrt (Real.exp_pos _).le
    _ = Real.sqrt q*Real.exp (-(z.re-(1/2)*Real.log (m : ℝ))) := by
      rw [mul_assoc,block_sqrt_exponential_scale (Nat.cast_pos.mpr hm)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hGeometry.1,hLeft]))
      (Real.sqrt_nonneg _)

theorem lag_band_tube_strip {a b ρ : ℝ} (ha : 2 ≤ a) (hρ : ρ ≤ 1/4)
    {z : ℂ} (hz : z ∈ closedRealTube a b ρ) : 0 ≤ z.re ∧ |z.im| ≤ 1/4 := by
  have h := closed_real_tube_coordinate_bounds hz
  exact ⟨by linarith only [h.1,ha,hρ],h.2.2.trans hρ⟩

end KacSecondMomentLimitSet
