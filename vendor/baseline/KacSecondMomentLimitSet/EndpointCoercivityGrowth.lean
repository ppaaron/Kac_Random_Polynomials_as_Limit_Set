import KacSecondMomentLimitSet.SecondMomentEndpointSmallBox

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem endpointEvaluationCoercivity_inv_eq (d : ℕ) :
    (endpointEvaluationCoercivity d)⁻¹ = 5 * Real.sqrt (d : ℝ) * (200 * (d : ℝ) ^ 2) ^ (d - 1) := by
  have hBase : (4 : ℝ) / (1 / (50 * (d : ℝ) ^ 2)) = 200 * (d : ℝ) ^ 2 := by
    rw [div_div_eq_mul_div, div_one]
    ring
  unfold endpointEvaluationCoercivity
  rw [inv_inv, hBase]
  norm_num
  ring

theorem endpointEvaluationCoercivity_inv_le_exp_cube {d : ℕ} (hd : 1 ≤ d) :
    (endpointEvaluationCoercivity d)⁻¹ ≤ Real.exp (205 * (d : ℝ) ^ 3) := by
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hRoot : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_iff.mpr ⟨hdNonneg, by nlinarith only [hdReal]⟩
  have hCube : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    have hSq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hdReal
    have hh := mul_le_mul_of_nonneg_left hSq hdNonneg
    nlinarith only [hh]
  have hPower : (200 * (d : ℝ) ^ 2) ^ (d - 1) ≤ Real.exp (200 * (d : ℝ) ^ 3) := by
    have hExp : 200 * (d : ℝ) ^ 2 ≤ Real.exp (200 * (d : ℝ) ^ 2) := by
      have hh := Real.add_one_le_exp (200 * (d : ℝ) ^ 2)
      linarith only [hh]
    calc
      _ ≤ Real.exp (200 * (d : ℝ) ^ 2) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hExp _
      _ = Real.exp (((d - 1 : ℕ) : ℝ) * (200 * (d : ℝ) ^ 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le d 1) : ((d - 1 : ℕ) : ℝ) ≤ d)
          (by positivity : (0 : ℝ) ≤ 200 * (d : ℝ) ^ 2)
        nlinarith only [hh]
  have hPref : 5 * (d : ℝ) ≤ Real.exp (5 * (d : ℝ)) := by
    have hh := Real.add_one_le_exp (5 * (d : ℝ))
    linarith only [hh]
  rw [endpointEvaluationCoercivity_inv_eq]
  calc
    _ ≤ (5 * (d : ℝ)) * Real.exp (200 * (d : ℝ) ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRoot (by norm_num)) hPower (by positivity) (by positivity)
    _ ≤ Real.exp (5 * (d : ℝ)) * Real.exp (200 * (d : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hPref (Real.exp_pos _).le
    _ = Real.exp (5 * (d : ℝ) + 200 * (d : ℝ) ^ 3) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hCube])

end KacSecondMomentLimitSet
