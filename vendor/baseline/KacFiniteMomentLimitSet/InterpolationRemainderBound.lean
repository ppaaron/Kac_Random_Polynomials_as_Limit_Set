import KacFiniteMomentLimitSet.LocalOrderedRolle
import KacFiniteMomentLimitSet.PolynomialSamplingBound

set_option autoImplicit false

open Polynomial Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem interpolation_polynomial_value_bound (f : ℕ → ℝ → ℝ) (S : Finset ℝ)
    (P : ℝ[X]) {a B₀ B₁ : ℝ} (ha : 0 ≤ a) (hB₁ : 0 ≤ B₁)
    (hS : ∀ r ∈ S, r ∈ Set.Icc a 1)
    (hD : ∀ j < S.card, ∀ x ∈ Set.Icc a 1, HasDerivAt (f j) (f (j + 1) x) x)
    (hDegree : P.degree < S.card) (hInterpolate : ∀ r ∈ S, P.eval r = f 0 r)
    (hValue : ∀ x ∈ Set.Icc a 1, |f 0 x| ≤ B₀)
    (hDerivative : ∀ x ∈ Set.Icc a 1, |f S.card x| ≤ B₁)
    {x : ℝ} (hx : x ∈ Set.Icc a 1) : |P.eval x| ≤ B₀ + B₁ := by
  let g (j : ℕ) (t : ℝ) := f j t - ((Polynomial.derivative^[j]) P).eval t
  have hDG : ∀ j < S.card, ∀ t ∈ Set.Icc a 1, HasDerivAt (g j) (g (j + 1) t) t := by
    intro j hj t ht
    have h := (hD j hj t ht).sub (((Polynomial.derivative^[j]) P).hasDerivAt t)
    simpa only [g, Function.iterate_succ_apply'] using h
  have hZero : ∀ r ∈ S, g 0 r = 0 := by
    intro r hr
    dsimp only [g, Function.iterate_zero_apply]
    rw [hInterpolate r hr, sub_self]
  have hGDerivative : ∀ t ∈ Set.Icc a 1, |g S.card t| ≤ B₁ := by
    intro t ht
    dsimp only [g]
    rw [Polynomial.iterate_derivative_eq_zero_of_degree_lt hDegree, Polynomial.eval_zero, sub_zero]
    exact hDerivative t ht
  have hError := local_root_finset_factorial_bound g S hDG hx hS hZero hB₁ hGDerivative
  have hWidth : 0 ≤ 1 - a := sub_nonneg.mpr (hx.1.trans hx.2)
  have hPower : (1 - a) ^ S.card ≤ 1 := pow_le_one₀ hWidth (by linarith only [ha])
  have hFactorial : (1 : ℝ) ≤ S.card.factorial := by exact_mod_cast Nat.factorial_pos S.card
  have hErrorBound : |f 0 x - P.eval x| ≤ B₁ := by
    apply hError.trans
    calc
      _ ≤ B₁ * (1 - a) ^ S.card := div_le_self (mul_nonneg hB₁ (pow_nonneg hWidth _)) hFactorial
      _ ≤ _ := mul_le_of_le_one_right hB₁ hPower
  calc
    _ = |f 0 x - (f 0 x - P.eval x)| := by congr 1; ring
    _ ≤ |f 0 x| + |f 0 x - P.eval x| := abs_sub _ _
    _ ≤ _ := add_le_add (hValue x hx) hErrorBound

theorem interpolation_polynomial_coefficient_bound (f : ℕ → ℝ → ℝ) (S : Finset ℝ)
    (P : ℝ[X]) {a B₀ B₁ : ℝ} {k : ℕ} (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (hB₁ : 0 ≤ B₁)
    (hS : ∀ r ∈ S, r ∈ Set.Icc a 1) (hCard : S.card ≤ k)
    (hD : ∀ j < S.card, ∀ x ∈ Set.Icc a 1, HasDerivAt (f j) (f (j + 1) x) x)
    (hDegree : P.degree < S.card) (hInterpolate : ∀ r ∈ S, P.eval r = f 0 r)
    (hValue : ∀ x ∈ Set.Icc a 1, |f 0 x| ≤ B₀)
    (hDerivative : ∀ x ∈ Set.Icc a 1, |f S.card x| ≤ B₁) :
    (∑ j : Fin k, |P.coeff j.val|) ≤ (B₀ + B₁) * polynomialSamplingConstant k := by
  apply polynomial_sampling_coefficient_bound k P (hDegree.trans_le (by exact_mod_cast hCard))
  intro i
  have hi := polynomialSamplingNode_mem k i
  exact interpolation_polynomial_value_bound f S P ha hB₁ hS hD hDegree hInterpolate hValue hDerivative
    ⟨ha₁.trans hi.1, hi.2⟩

end KacFiniteMomentLimitSet
