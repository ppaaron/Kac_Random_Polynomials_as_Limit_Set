import KacLimitSet2611.PolynomialQuotientSignMixing

/-! Uniform bounds for the event that some monic square of prescribed
degree divides the reduced sign polynomial. -/
open Polynomial Finset

namespace KacLimitSet2611

theorem card_modThree_squareFactors_fraction_le
    {N d : ℕ} (hd : 0<d) (hN : 2*d≤N) :
    ((modularSquareFactorSignPatterns 3 d N).card:ℝ)/(2:ℝ)^N ≤ (3/4:ℝ)^d := by
  have hfixed (p : MonicSignConstantFactor 3 d) :
      ((modularDivisibilitySignPatterns N (p.1^2)).card:ℝ)/(2:ℝ)^N ≤ ((2:ℝ)^(2*d))⁻¹ := by
    calc
      _ ≤ ((2:ℝ)^(N-2*d))/(2:ℝ)^N := div_le_div_of_nonneg_right
        (by exact_mod_cast card_modThree_square_divisibility_sign_patterns hd hN p) (by positivity)
      _ = _ := by
        have h : (2:ℝ)^N=(2:ℝ)^(N-2*d)*(2:ℝ)^(2*d) := by
          rw [←pow_add]
          congr 1
          omega
        rw [h]
        field_simp
  apply (card_modularSquareFactorSignPatterns_le_of_fixed_factor hd (by positivity) hfixed).trans
  have h₁ : (2:ℝ)*3^(d-1)≤3^d := calc
    _ ≤ 3*3^(d-1) := mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤3) (by positivity)
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤d)]
  calc
    _ ≤ 3^d*((2:ℝ)^(2*d))⁻¹ := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [pow_mul,(by norm_num : (2:ℝ)^2=4),div_pow,div_eq_mul_inv]

theorem card_modular_squareFactors_fraction_le
    {q N d : ℕ} [NeZero q] (hq : Odd q) (hd : 0<d) :
    ((modularSquareFactorSignPatterns q d N).card:ℝ)/(2:ℝ)^N ≤
      (2:ℝ)*(q:ℝ)^(d-1) * (((q:ℝ)^(2*d))⁻¹ +
        Real.exp (-((N/(2*d):ℕ):ℝ)/(8*(q:ℝ)^2))) := by
  apply card_modularSquareFactorSignPatterns_le_of_fixed_factor hd (by positivity)
  intro p
  have hu : IsUnit (p.1.coeff 0) := by
    rcases p.2.2.2 with h | h
    · rw [h]; exact isUnit_one
    · rw [h]; exact isUnit_one.neg
  have hu₂ : IsUnit ((p.1^2).coeff 0) := by
    simpa [pow_two,mul_coeff_zero] using hu.pow 2
  have hd₂ : (p.1^2).natDegree=2*d := by rw [pow_two,p.2.1.natDegree_mul p.2.1,p.2.2.1,two_mul]
  simpa only [hd₂,zpow_neg,zpow_natCast] using
    signPolynomialOfBool_modulus_divisibility_fraction_le (N:=N) hq (p.2.1.pow 2) hu₂

end KacLimitSet2611
