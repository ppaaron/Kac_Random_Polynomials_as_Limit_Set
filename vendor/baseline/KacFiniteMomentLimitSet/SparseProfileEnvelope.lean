import KacFiniteMomentLimitSet.ExponentialPowerEnvelope

set_option autoImplicit false

/-! Logarithmic thickness of a signed sparse transition interval, after
the substitution x = -log(tanh u) used in B.16. -/

open Set

namespace KacFiniteMomentLimitSet

noncomputable def sparseExponentialProfile {k : ℕ} (c t : Fin k → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-2 * x)) * exponentialSum c t x

theorem profile_factor_square_bounds {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-2 * x) ∧ 1 - Real.exp (-2 * x) ≤ 2 * x := by
  have hd : 0 < 1 + 2 * x := by linarith
  have hExp : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
    have h := Real.add_one_le_exp (2 * x)
    have he : -2 * x = -(2 * x) := by ring
    rw [he, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hd).mpr (by linarith)
  have hGeom : x / 2 ≤ 1 - (1 + 2 * x)⁻¹ := by
    have he : 1 - (1 + 2 * x)⁻¹ = (2 * x) / (1 + 2 * x) := by
      field_simp [hd.ne']
      <;> ring
    rw [he]
    apply (le_div_iff₀ hd).mpr
    have h := mul_nonneg hx.le (sub_nonneg.mpr hx₁)
    nlinarith
  constructor
  · linarith
  · have h := Real.add_one_le_exp (-2 * x)
    linarith

theorem profile_factor_bounds {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    Real.sqrt x / 2 ≤ Real.sqrt (1 - Real.exp (-2 * x)) ∧
      Real.sqrt (1 - Real.exp (-2 * x)) ≤ 2 * Real.sqrt x := by
  have h := profile_factor_square_bounds hx hx₁
  have hw : 0 ≤ 1 - Real.exp (-2 * x) := by linarith [h.1]
  have hW := Real.sq_sqrt hw
  have hX := Real.sq_sqrt hx.le
  have hWN := Real.sqrt_nonneg (1 - Real.exp (-2 * x))
  have hXN := Real.sqrt_nonneg x
  constructor <;> nlinarith

theorem sparse_profile_power_envelope {k : ℕ} (c t : Fin k → ℝ)
    {x r : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hlo : Real.exp (-r) ≤ |sparseExponentialProfile c t x|)
    (hhi : |sparseExponentialProfile c t x| ≤ Real.exp r) :
    (Real.exp (-r) / 2) * x ^ (-(1 / 2 : ℝ)) ≤ |exponentialSum c t x| ∧
      |exponentialSum c t x| ≤ (2 * Real.exp r) * x ^ (-(1 / 2 : ℝ)) := by
  have h := profile_factor_bounds hx hx₁
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hL : 0 ≤ |exponentialSum c t x| := abs_nonneg _
  have he : |sparseExponentialProfile c t x| =
      Real.sqrt (1 - Real.exp (-2 * x)) * |exponentialSum c t x| := by
    rw [sparseExponentialProfile, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [he] at hlo hhi
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← div_eq_mul_inv]
  constructor
  · apply (div_le_iff₀ hs).mpr
    have hU := mul_le_mul_of_nonneg_right h.2 hL
    nlinarith
  · apply (le_div_iff₀ hs).mpr
    have hD := mul_le_mul_of_nonneg_right h.1 hL
    nlinarith

/-- Every connected transition interval in the x-coordinate has logarithmic
length O(k(1+r)), uniformly over exponents, amplitudes, and signs. -/
theorem sparse_profile_logarithmic_width {k : ℕ} (c t : Fin k → ℝ)
    {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 0 ≤ r)
    (hBand : ∀ x ∈ Icc a b,
      Real.exp (-r) ≤ |sparseExponentialProfile c t x| ∧
        |sparseExponentialProfile c t x| ≤ Real.exp r) :
    Real.log (b / a) ≤ 128 * (k : ℝ) * (1 + r) := by
  let α := Real.exp (-r) / 2
  let β := 2 * Real.exp r
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hαβ : α ≤ β := by
    have h := Real.exp_le_exp.mpr (show -r ≤ r by linarith)
    dsimp [α, β]
    nlinarith [Real.exp_pos r]
  have hEnvelope : ∀ x ∈ Icc a b,
      α * x ^ (-(1 / 2 : ℝ)) ≤ |exponentialSum c t x| ∧
        |exponentialSum c t x| ≤ β * x ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    exact sparse_profile_power_envelope c t (ha.trans_le hx.1) (hx.2.trans hb)
      (hBand x hx).1 (hBand x hx).2
  have hWidth := exponential_sum_power_envelope c t ha hab hα hαβ hEnvelope
  have hRatio : β / α = 4 * Real.exp (2 * r) := by
    dsimp [α, β]
    calc
      _ = 4 * (Real.exp r / Real.exp (-r)) := by field_simp; norm_num
      _ = 4 * Real.exp (r - -r) := by rw [Real.exp_sub]
      _ = _ := by congr 1; congr 1; ring
  have hLog : Real.log (β / α) = Real.log 4 + 2 * r := by
    rw [hRatio, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
  have hLog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h
    exact h
  rw [hLog] at hWidth
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hBound : 32 * (1 + (Real.log 4 + 2 * r)) ≤ 128 * (1 + r) := by linarith
  have hFinal := mul_le_mul_of_nonneg_right hBound hk
  nlinarith only [hWidth, hFinal]

end KacFiniteMomentLimitSet
