import KacFiniteMomentLimitSet.FilteredPerturbationOperator
import KacFiniteMomentLimitSet.ComplexGridBudget
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

open Set Metric Complex Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem analytic_tube_real_C1_bound {H : ℂ → ℂ} {a b ρ η : ℝ}
    (hρ : 0 < ρ) (hH : AnalyticOnNhd ℂ H (closedRealTube a b ρ))
    (hBound : ∀ z ∈ closedRealTube a b ρ, ‖H z‖ ≤ η) :
    ContinuousOn (fun u : ℝ => (H (u : ℂ)).re) (Icc a b) ∧
      ∀ u ∈ Icc a b, |(H (u : ℂ)).re| ≤ η ∧
        |deriv (fun t : ℝ => (H (t : ℂ)).re) u| ≤ (2 / ρ) * η := by
  have hPoint (u : ℝ) (hu : u ∈ Icc a b) : (u : ℂ) ∈ closedRealTube a b ρ :=
    ⟨u, hu, by simpa only [sub_self, norm_zero] using hρ.le⟩
  constructor
  · intro u hu
    exact ((hH (u : ℂ) (hPoint u hu)).differentiableAt.hasDerivAt.real_of_complex).continuousAt.continuousWithinAt
  · intro u hu
    refine ⟨(Complex.abs_re_le_norm _).trans (hBound _ (hPoint u hu)), ?_⟩
    have hDeriv := analytic_tube_iteratedDeriv_bound hρ (by linarith only [hρ] : ρ / 2 + 0 ≤ ρ)
      hH hBound 1 (z := (u : ℂ)) (show (u : ℂ) ∈ closedRealTube a b 0 from ⟨u, hu, by simp⟩)
    have hReal := ((hH (u : ℂ) (hPoint u hu)).differentiableAt.hasDerivAt.real_of_complex).deriv
    rw [hReal]
    have hCompare := (Complex.abs_re_le_norm (deriv H (u : ℂ))).trans (by
      simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] using hDeriv)
    exact hCompare.trans_eq (by field_simp)

theorem eventually_stretched_exponential_absorb {κ c₀ : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c₀) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      M * Real.exp (-c₀ * T ^ κ) < Real.exp (-(c₀ / 2) * T ^ κ) := by
  have hGrowth := eventually_stretched_exp_linear_lower hκ (half_pos hc₀) (2 * (|M| + 1))
  filter_upwards [hGrowth, eventually_ge_atTop (1 : ℝ)] with T hGrowth hT
  have hFactor : M < Real.exp ((c₀ / 2) * T ^ κ) := by
    have hNonneg := mul_nonneg (abs_nonneg M) (sub_nonneg.mpr hT)
    nlinarith only [hGrowth, hNonneg, le_abs_self M, abs_nonneg M, hT]
  have h := mul_lt_mul_of_pos_right hFactor (Real.exp_pos (-c₀ * T ^ κ))
  rw [← Real.exp_add] at h
  exact h.trans_eq (by congr 1; ring)

theorem eventually_analytic_tube_real_C1_small {κ c₀ ρ : ℝ}
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hρ : 0 < ρ) :
    ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, ∀ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (closedRealTube a b ρ) →
      (∀ z ∈ closedRealTube a b ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
      ∀ u ∈ Icc a b, |(H (u : ℂ)).re| < Real.exp (-(c₀ / 2) * T ^ κ) ∧
        |deriv (fun t : ℝ => (H (t : ℂ)).re) u| < Real.exp (-(c₀ / 2) * T ^ κ) := by
  filter_upwards [eventually_stretched_exponential_absorb hκ hc₀ (1 + 2 / ρ)] with T hSmall
  intro a b H hH hBound u hu
  have h := (analytic_tube_real_C1_bound hρ hH hBound).2 u hu
  have hPos : 0 ≤ 2 / ρ := by positivity
  constructor
  · exact h.1.trans_lt ((le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [hPos])).trans_lt hSmall)
  · exact h.2.trans_lt ((mul_le_mul_of_nonneg_right (by linarith : 2 / ρ ≤ 1 + 2 / ρ)
      (Real.exp_pos _).le).trans_lt hSmall)

end KacFiniteMomentLimitSet
