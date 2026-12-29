import KacFiniteMomentLimitSet.UniformBiasTolerance
import KacFiniteMomentLimitSet.TruncationVariance

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sqrt_sub_one_abs_le {v : ℝ} (hv : 0 ≤ v) : |Real.sqrt v - 1| ≤ |v - 1| := by
  have hFactor : |v - 1| = |Real.sqrt v - 1| * (Real.sqrt v + 1) := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt v + 1 by positivity), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt hv]
  rw [hFactor]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [Real.sqrt_nonneg v])

theorem truncation_sqrt_variance_error {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B : ℝ} (hB : 1 ≤ B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    |Real.sqrt (truncationVariance ν B) - 1| ≤
      (4 * (∫ x : ℝ, |x| ^ p ∂ν) + 4 * (∫ x : ℝ, |x| ^ p ∂ν) ^ 2) * B ^ (2 - p) :=
  (sqrt_sub_one_abs_le (truncationVariance_nonneg ν B)).trans
    (truncation_variance_bound hB hp hM hMean hSecond hMass)

theorem sparseBlockScale_uniform_variance_correction {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p κ : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (C D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      let B := (sparseBlockScale T q : ℝ) ^ (2 / (p + 2))
      1 ≤ B → 1 / 2 ≤ ν.real (truncationSet B) →
      ∀ w : ℂ, ‖w‖ ≤ C * T → ‖((Real.sqrt (truncationVariance ν B) - 1 : ℝ) : ℂ) * w‖ ≤
        Real.exp (-D * T ^ κ) := by
  have hSmall := sparseBlockScale_uniform_constant_power_error hκ hκ₁
    (mul_pos (by norm_num : (0 : ℝ) < 2) (tailExponent_pos hp))
    ((4 * (∫ x : ℝ, |x| ^ p ∂ν) + 4 * (∫ x : ℝ, |x| ^ p ∂ν) ^ 2) * C) 1 D
  filter_upwards [hSmall] with T hSmall
  intro q hq hqSmall B hB hMass w hw
  have h := truncation_sqrt_variance_error hB hp.le hM hMean hSecond hMass
  have hm : 0 < (sparseBlockScale T q : ℝ) := Nat.cast_pos.mpr (sparseBlockScale_pos T q)
  have hPower : B ^ (2 - p) = (sparseBlockScale T q : ℝ) ^ (-(2 * tailExponent p)) := by
    dsimp only [B]
    rw [← Real.rpow_mul hm.le]
    congr 1
    unfold tailExponent
    field_simp
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul h hw (norm_nonneg w)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hB) _))).trans
  rw [hPower]
  have hFinal := hSmall q hq hqSmall
  simp only [Real.rpow_one] at hFinal
  convert hFinal using 1 <;> ring

end KacFiniteMomentLimitSet
