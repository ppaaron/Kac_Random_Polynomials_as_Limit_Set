import KacFiniteMomentLimitSet.SeparatedLagrangeBound

set_option autoImplicit false

open Finset Polynomial Matrix KacFiniteMomentLimitSet
open scoped BigOperators Matrix

namespace KacSecondMomentLimitSet

noncomputable def weightedPowerMatrix {d : ℕ} (z w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => w i * z i ^ j.val)

theorem weightedPowerMatrix_coordinate_inverse_bound {d : ℕ} (z w u : Fin d → ℝ)
    {step c D : ℝ} (hStep : 0 < step) (hc : 0 < c) (hD : 0 ≤ D)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |z i - z j|)
    (hNode : ∀ i, |z i| ≤ 1) (hWeight : ∀ i, c ≤ w i)
    (hBound : ∀ i, |((weightedPowerMatrix z w) *ᵥ u) i| ≤ D) (j : Fin d) :
    |u j| ≤ D * ((4 / step) ^ (d - 1) / c) := by
  classical
  let P : ℝ[X] := ∑ k : Fin d, Polynomial.monomial k.val (u k)
  have hDegree : P.degree < d := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    simp only [P, Polynomial.finset_sum_coeff]
    apply sum_eq_zero
    intro i _hi
    rw [Polynomial.coeff_monomial]
    exact if_neg (Nat.ne_of_lt (i.isLt.trans_le hk))
  have hCoeff : P.coeff j.val = u j := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [sum_eq_single j]
    · simp
    · intro i _hi hij
      exact if_neg (fun h => hij (Fin.ext h))
    · simp
  have hEval (i : Fin d) : ((weightedPowerMatrix z w) *ᵥ u) i = w i * P.eval (z i) := by
    simp only [weightedPowerMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct,
      P, Polynomial.eval_finset_sum, Polynomial.eval_monomial, Finset.mul_sum]
    apply sum_congr rfl
    intro k _hk
    ring
  have hValues (i : Fin d) : |P.eval (z i)| ≤ D / c := by
    have hh := hBound i
    rw [hEval, abs_mul, abs_of_pos (hc.trans_le (hWeight i))] at hh
    apply (le_div_iff₀ hc).mpr
    have hMul := mul_le_mul_of_nonneg_right (hWeight i) (abs_nonneg (P.eval (z i)))
    nlinarith only [hh, hMul]
  have hCoeffBound := abs_coeff_le_of_separated_samples z hStep hSep hNode
    (div_nonneg hD hc.le) hDegree hValues j.isLt
  rw [hCoeff] at hCoeffBound
  have hBinomial : (2 : ℝ) ^ (d - 1) * ((d - 1).choose j.val : ℝ) ≤ (4 : ℝ) ^ (d - 1) := by
    have hh : ((d - 1).choose j.val : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast Nat.choose_le_two_pow (d - 1) j.val
    calc
      _ ≤ (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hFactorial : (1 : ℝ) ≤ ((d - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d - 1)
  have hDenominator : step ^ (d - 1) ≤ step ^ (d - 1) * ((d - 1).factorial : ℝ) :=
    le_mul_of_one_le_right (pow_pos hStep _).le hFactorial
  apply hCoeffBound.trans
  calc
    _ = ((D / c) * ((2 : ℝ) ^ (d - 1) * ((d - 1).choose j.val : ℝ))) /
        (step ^ (d - 1) * ((d - 1).factorial : ℝ)) := by simp only [one_pow, mul_one]; ring
    _ ≤ ((D / c) * (4 : ℝ) ^ (d - 1)) / (step ^ (d - 1) * ((d - 1).factorial : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBinomial (div_nonneg hD hc.le)) (by positivity)
    _ ≤ ((D / c) * (4 : ℝ) ^ (d - 1)) / step ^ (d - 1) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hStep _) hDenominator
    _ = _ := by rw [div_pow]; ring

theorem weightedPowerMatrix_sqNorm_lower {d : ℕ} (hd : 0 < d) (z w : Fin d → ℝ)
    {step c : ℝ} (hStep : 0 < step) (hc : 0 < c)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |z i - z j|)
    (hNode : ∀ i, |z i| ≤ 1) (hWeight : ∀ i, c ≤ w i) (u : Fin d → ℝ) :
    ((Real.sqrt (d : ℝ) * ((4 / step) ^ (d - 1) / c))⁻¹) ^ 2 * (∑ j, u j ^ 2) ≤
      ∑ j, (((weightedPowerMatrix z w) *ᵥ u) j) ^ 2 := by
  let W := ∑ j : Fin d, (((weightedPowerMatrix z w) *ᵥ u) j) ^ 2
  let D := Real.sqrt W
  let K := (4 / step) ^ (d - 1) / c
  have hW : 0 ≤ W := sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hK : 0 < K := by dsimp only [K]; positivity
  have hBound (i : Fin d) : |((weightedPowerMatrix z w) *ᵥ u) i| ≤ D := by
    apply (sq_le_sq₀ (abs_nonneg _) hD).mp
    rw [sq_abs, show D ^ 2 = W from Real.sq_sqrt hW]
    exact single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hCoordinate (i : Fin d) : u i ^ 2 ≤ W * K ^ 2 := by
    have hh := weightedPowerMatrix_coordinate_inverse_bound z w u hStep hc hD hSep hNode hWeight hBound i
    have hSquare := pow_le_pow_left₀ (abs_nonneg _) hh 2
    change |u i| ^ 2 ≤ (D * K) ^ 2 at hSquare
    rwa [sq_abs, mul_pow, show D ^ 2 = W from Real.sq_sqrt hW] at hSquare
  have hSum : (∑ j : Fin d, u j ^ 2) ≤ (d : ℝ) * (W * K ^ 2) := by
    exact (sum_le_sum (fun j _ => hCoordinate j)).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left hSum (sq_nonneg ((Real.sqrt (d : ℝ) * K)⁻¹))).trans_eq ?_
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [inv_pow, mul_pow, Real.sq_sqrt hdReal.le]
  field_simp [hdReal.ne', hK.ne']
  rfl

end KacSecondMomentLimitSet
