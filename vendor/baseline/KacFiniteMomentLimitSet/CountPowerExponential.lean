import KacFiniteMomentLimitSet.ShortCellSamplingScales
import KacFiniteMomentLimitSet.ComplexGridBudget

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_sublinear_count_power_budget {κ C K η : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hC : 0 < C) (hK : 0 < K) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (1 + T ^ κ) →
      (K * (m : ℝ)) ^ m ≤ Real.exp (η * T) := by
  let v : ℝ := (1 - κ) / 2
  have hv : 0 < v := by dsimp only [v]; linarith only [hκ₁]
  have hp : κ + v < 1 := by dsimp only [v]; linarith only [hκ₁]
  have hExp := eventually_stretched_exp_linear_lower hv (by norm_num : (0 : ℝ) < 1) (2 * K * C)
  simp only [one_mul] at hExp
  have hPower := eventually_rpow_below_linear hp hη (2 * C)
  filter_upwards [hExp, hPower, eventually_ge_atTop (1 : ℝ)] with T hExp hPower hT
  intro m hm
  by_cases hm₀ : m = 0
  · subst m
    simp only [pow_zero]
    exact Real.one_le_exp (mul_nonneg hη.le (zero_le_one.trans hT))
  have hmPos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₀)
  have hTPos : 0 < T := zero_lt_one.trans_le hT
  have hPowOne : 1 ≤ T ^ κ := Real.one_le_rpow hT hκ.le
  have hPowLinear : T ^ κ ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hκ₁.le
  have hmPower : (m : ℝ) ≤ 2 * C * T ^ κ := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hPowOne] : 1 + T ^ κ ≤ 2 * T ^ κ) hC.le
    nlinarith only [hm, h]
  have hmLinear : (m : ℝ) ≤ 2 * C * T :=
    hmPower.trans (mul_le_mul_of_nonneg_left hPowLinear (by positivity))
  have hKm : 0 < K * (m : ℝ) := mul_pos hK hmPos
  have hLog : Real.log (K * (m : ℝ)) ≤ T ^ v := by
    apply (Real.log_le_iff_le_exp hKm).mpr
    exact (mul_le_mul_of_nonneg_left hmLinear hK.le).trans (by nlinarith only [hExp])
  have hExponent : (m : ℝ) * Real.log (K * (m : ℝ)) ≤ η * T := by
    calc
      _ ≤ (m : ℝ) * T ^ v := mul_le_mul_of_nonneg_left hLog hmPos.le
      _ ≤ (2 * C * T ^ κ) * T ^ v := mul_le_mul_of_nonneg_right hmPower (Real.rpow_nonneg hTPos.le _)
      _ = (2 * C) * T ^ (κ + v) := by rw [Real.rpow_add hTPos]; ring
      _ ≤ _ := hPower
  calc
    _ = Real.exp ((m : ℝ) * Real.log (K * (m : ℝ))) := by rw [Real.exp_nat_mul, Real.exp_log hKm]
    _ ≤ _ := Real.exp_le_exp.mpr hExponent

end KacFiniteMomentLimitSet
