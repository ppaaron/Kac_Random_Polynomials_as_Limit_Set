import KacSecondMomentLimitSet.StretchedExponentialDominance
import KacFiniteMomentLimitSet.PolynomialExpDominance

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem eventually_polynomial_double_exponential_tail {κ c C K D : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C) (hK : 0 ≤ K) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      K*(1+L)^n*Real.exp (-Real.exp (c*L^κ)/C) ≤ Real.exp (-D*L) := by
  obtain ⟨H,hH,hPolynomial⟩ := exists_exp_dominates_shifted_power hK (show (0 : ℝ) < 1 by norm_num) n
  have hLinear := eventually_linear_le_exp_rpow hκ hc (C*(D+1))
  filter_upwards [hLinear,eventually_ge_atTop H] with L hL hLH
  have hExp : Real.exp (-Real.exp (c*L^κ)/C) ≤ Real.exp (-(D+1)*L) := by
    apply Real.exp_le_exp.mpr
    have hBound := (le_div_iff₀ hC).mpr (by nlinarith only [hL] : ((D+1)*L)*C ≤ Real.exp (c*L^κ))
    simpa only [neg_div,neg_mul] using neg_le_neg hBound
  calc
    _ ≤ Real.exp L*Real.exp (-(D+1)*L) :=
      mul_le_mul (by simpa only [one_mul] using hPolynomial L hLH) hExp (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end KacSecondMomentLimitSet
