import KacFiniteMomentLimitSet.GaussianTailGeometry

set_option autoImplicit false

open Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def gaussianCoreRight (T : ℝ) : ℝ := T / 2 - Real.log T

theorem gaussianCoreRight_effective_length {T : ℝ} (hT : 0 < T) :
    Real.exp T * Real.exp (-2 * gaussianCoreRight T) = T ^ 2 := by
  rw [← Real.exp_add]
  have hArg : T + -2 * gaussianCoreRight T = (2 : ℕ) * Real.log T := by unfold gaussianCoreRight; push_cast; ring
  rw [hArg, Real.exp_nat_mul, Real.exp_log hT]

theorem gaussian_core_tail_uniform_tolerance {κ C : ℝ} (hκ₁ : κ < 1) (hC : 0 ≤ C) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      ∀ G : ℤ → ℝ, (∀ j : ℕ, |gaussianNegativeCoefficients G j| ≤ C * T * ((j : ℝ) + 1)) →
      ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → z.re ≤ gaussianCoreRight T →
        ‖complexGaussianDegreeRaw n G σ z -
          complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z‖ ≤
            Real.exp (-D * T ^ κ) := by
  have hPref := (Real.tendsto_exp_div_pow_atTop 1).eventually (eventually_ge_atTop (32 * C))
  filter_upwards [hPref, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (10 + 4 * max D 0)] with T hPref hT hLarge
  intro n hn G hG σ hσ z hx hy hz
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hCT : 0 ≤ C * T := mul_nonneg hC hT₀.le
  have hEnvelope : 32 * C * T ≤ Real.exp T := by
    simp only [pow_one] at hPref
    exact (le_div_iff₀ hT₀).mp hPref
  have hU : gaussianCoreRight T ≤ T / 2 := by
    unfold gaussianCoreRight
    linarith only [Real.log_nonneg hT]
  have hRate : Real.exp (-((n : ℝ) + 1) * Real.exp (-2 * gaussianCoreRight T) / 4) ≤ Real.exp (-T ^ 2 / 4) := by
    have hMul := mul_le_mul_of_nonneg_right hn (Real.exp_pos (-2 * gaussianCoreRight T)).le
    rw [gaussianCoreRight_effective_length hT₀] at hMul
    apply Real.exp_le_exp.mpr
    have hNonneg := Real.exp_pos (-2 * gaussianCoreRight T)
    nlinarith only [hMul, hNonneg]
  have hTκ : T ^ κ ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hκ₁.le
  have hDκ : D * T ^ κ ≤ max D 0 * T :=
    (mul_le_mul_of_nonneg_right (le_max_left D 0) (Real.rpow_nonneg hT₀.le _)).trans
      (mul_le_mul_of_nonneg_left hTκ (le_max_right D 0))
  have hQuadratic : (5 / 2 : ℝ) * T - T ^ 2 / 4 ≤ -D * T ^ κ := by
    have h := mul_le_mul_of_nonneg_right hLarge hT₀.le
    nlinarith only [h, hDκ]
  apply (complexGaussianDegreeRaw_tail_rectangle hCT hσ hG n hx hy hz).trans
  calc
    _ ≤ (32 * C * T) * Real.exp ((3 / 2 : ℝ) * T) * Real.exp (-T ^ 2 / 4) := by
      have hE := Real.exp_le_exp.mpr (show 3 * gaussianCoreRight T ≤ (3 / 2 : ℝ) * T by linarith only [hU])
      have hBound := mul_le_mul
        (mul_le_mul_of_nonneg_left hE (show 0 ≤ 32 * C * T by positivity)) hRate
        (Real.exp_pos _).le (by positivity)
      convert hBound using 1 <;> ring
    _ ≤ Real.exp T * Real.exp ((3 / 2 : ℝ) * T) * Real.exp (-T ^ 2 / 4) := by gcongr
    _ = Real.exp ((5 / 2 : ℝ) * T - T ^ 2 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hQuadratic

end KacFiniteMomentLimitSet
