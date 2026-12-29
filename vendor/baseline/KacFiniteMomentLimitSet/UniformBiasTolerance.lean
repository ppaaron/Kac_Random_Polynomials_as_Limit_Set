import KacFiniteMomentLimitSet.SignedTruncationBias
import KacFiniteMomentLimitSet.PowerScaleErrors

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sparseBlockScale_uniform_constant_power_error {κ c : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hc : 0 < c) (M E D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      M * T ^ E * (sparseBlockScale T q : ℝ) ^ (-c) ≤ Real.exp (-D * T ^ κ) := by
  filter_upwards [sparseBlockScale_uniform_stretched_error hκ hκ₁ hc (E + 1) D,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop M] with T hSmall hT hM
  intro q hq hqSmall
  apply le_trans _ (hSmall q hq hqSmall)
  rw [Real.rpow_add (zero_lt_one.trans_le hT), Real.rpow_one]
  have h := mul_le_mul_of_nonneg_right hM
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hT) E)
      (Real.rpow_nonneg (Nat.cast_nonneg (sparseBlockScale T q)) (-c)))
  nlinarith only [h]

theorem sparseBlockScale_uniform_signed_bias_tolerance {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p κ : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 →
        ‖complexNormalizedSection (fun j => σ ^ j * sparseTailMean ν (sparseBlockScale T q) p j) n z‖ ≤
          Real.exp (-D * T ^ κ) := by
  have hSmall := sparseBlockScale_uniform_constant_power_error hκ hκ₁
    (mul_pos (by norm_num : (0 : ℝ) < 3) (tailExponent_pos hp))
    (16 * ((∫ x : ℝ, |x| ^ p ∂ν) ^ 2 * (1 + 1 / (3 * tailExponent p)))) 0 (2 * D)
  filter_upwards [hSmall] with T hSmall
  intro q hq hqSmall n σ hσ z hx hy
  have hSq := complex_signed_sparse_truncation_bias_square_bound (sparseBlockScale_pos T q) hp hM n hσ hx hy
  have hBound := hSmall q hq hqSmall
  simp only [Real.rpow_zero, mul_one] at hBound
  have hExp : Real.exp (-(2 * D) * T ^ κ) = Real.exp (-D * T ^ κ) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hExp] at hBound
  have hSquare : ‖complexNormalizedSection
      (fun j => σ ^ j * sparseTailMean ν (sparseBlockScale T q) p j) n z‖ ^ 2 ≤ Real.exp (-D * T ^ κ) ^ 2 := by
    apply hSq.trans
    convert hBound using 1 <;> ring
  have hPos := Real.exp_pos (-D * T ^ κ)
  nlinarith only [hSquare, hPos]

end KacFiniteMomentLimitSet
