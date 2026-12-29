import KacFiniteMomentLimitSet.MomentCouplingErrorScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem couplingScalePolynomial_nonneg {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) (ρ : ℝ) :
    0 ≤ couplingScalePolynomial A ρ u := by
  unfold couplingScalePolynomial
  positivity

theorem couplingScalePolynomial_scale {A C T : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hT : 1 ≤ T) (ρ : ℝ) :
    couplingScalePolynomial A ρ (C * T) ≤ couplingScalePolynomial A ρ C * T ^ 2 := by
  have hTT : 0 ≤ T ^ 2 - T := by nlinarith only [hT]
  have hL : 0 ≤ 10368 * A * C + 2 * Real.exp (2 * ρ) *
      (10368 * A * C + 331776 * Real.exp 1 * C) := by positivity
  have h := mul_nonneg hL hTT
  unfold couplingScalePolynomial
  nlinarith only [h]

theorem sparseBlockScale_uniform_signed_coupling_tolerance {p κ A C : ℝ}
    (hp : 2 < p) (hp₁ : p < 3) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ρ D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      2 * complexCouplingErrorBound A ((p - 2) / 512)
        ((sparseBlockScale T q : ℝ) ^ (2 / (p + 2))) (C * T)
        (momentCouplingLength (sparseBlockScale T q) p)
        (Real.log (sparseBlockScale T q : ℝ) / 2 - ρ) ≤ Real.exp (-D * T ^ κ) := by
  have hSmall := sparseBlockScale_uniform_stretched_error hκ hκ₁
    (momentErrorExponent_pos hp) 3 (2 * D)
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * couplingScalePolynomial A ρ C)] with T hSmall hT hConst
  intro q hq hqSmall
  have hSaving := moment_coupling_error_square_saving (sparseBlockScale_pos T q)
    hp hp₁ hA (mul_nonneg hC (zero_le_one.trans hT)) ρ
  have hPoly := couplingScalePolynomial_scale hA hC hT ρ
  have hm : 0 ≤ (sparseBlockScale T q : ℝ) ^ (-momentErrorExponent p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hSq : (2 * complexCouplingErrorBound A ((p - 2) / 512)
      ((sparseBlockScale T q : ℝ) ^ (2 / (p + 2))) (C * T)
      (momentCouplingLength (sparseBlockScale T q) p)
      (Real.log (sparseBlockScale T q : ℝ) / 2 - ρ)) ^ 2 ≤ Real.exp (-(2 * D) * T ^ κ) := by
    calc
      _ ≤ 4 * (couplingScalePolynomial A ρ (C * T) *
          (sparseBlockScale T q : ℝ) ^ (-momentErrorExponent p)) := by nlinarith only [hSaving]
      _ ≤ 4 * ((couplingScalePolynomial A ρ C * T ^ 2) *
          (sparseBlockScale T q : ℝ) ^ (-momentErrorExponent p)) := by gcongr
      _ ≤ T ^ (3 : ℝ) * (sparseBlockScale T q : ℝ) ^ (-momentErrorExponent p) := by
        norm_num only [Real.rpow_ofNat]
        have h := mul_le_mul_of_nonneg_right hConst (mul_nonneg (sq_nonneg T) hm)
        nlinarith only [h]
      _ ≤ _ := hSmall q hq hqSmall
  have hExp : Real.exp (-D * T ^ κ) ^ 2 = Real.exp (-(2 * D) * T ^ κ) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hPos := Real.exp_pos (-D * T ^ κ)
  rw [← hExp] at hSq
  nlinarith only [hSq, hPos]

end KacFiniteMomentLimitSet
