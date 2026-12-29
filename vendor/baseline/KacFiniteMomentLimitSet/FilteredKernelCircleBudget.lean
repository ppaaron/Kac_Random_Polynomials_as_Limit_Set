import KacFiniteMomentLimitSet.FilteredKernelRadius
import KacFiniteMomentLimitSet.FilteredKernelVariance

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def shortKernelCircleScale (B θ : ℝ) (h : ℕ) : ℝ :=
  (2 * B + 2 * Real.sqrt (32 * (h : ℝ))) * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h

theorem shortKernelCircleScale_pos {B θ : ℝ} (hB : 0 < B) (h : ℕ) :
    0 < shortKernelCircleScale B θ h := by
  unfold shortKernelCircleScale
  have hSqrt := Real.sqrt_nonneg (32 * (h : ℝ))
  positivity

set_option maxHeartbeats 1200000 in
theorem filtered_high_kernel_circle_budget
    (E F D : Finset ℕ) {t R ℓ θ B : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ) (hB : 0 < B)
    {h q : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ)))
    (z : ℂ) (hz : 7 * t / 8 ≤ z.re) :
    (∀ i : ℕ, ‖filteredHighDerivativeKernel E F t h q i z‖ * (B * Real.sqrt ((i : ℝ) + 1)) ≤
      shortKernelCircleScale B θ h) ∧
    (∑ i ∈ D, 2 * ‖filteredHighDerivativeKernel E F t h q i z‖ ^ 2) ≤ (shortKernelCircleScale B θ h) ^ 2 := by
  let G := Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h
  let V := Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * (1 / 8 : ℝ) ^ h
  have hG : 0 < G := by dsimp only [G]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hVBound : 2 * V ≤ shortKernelCircleScale B θ h := by
    have hPow : (1 / 8 : ℝ) ^ h ≤ (1 / 4 : ℝ) ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
    have h := mul_le_mul_of_nonneg_left hPow
      (show 0 ≤ 2 * Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) by positivity)
    have hBG : 0 ≤ 2 * B * G := by positivity
    dsimp only [V, G, shortKernelCircleScale] at *
    nlinarith only [h, hBG]
  refine ⟨?_, ?_⟩
  · intro i
    have hRadius := filtered_high_kernel_radius_decay E F ht htSmall hR hℓ hStep hq hqh hS hSlope hScale i z hz
    have hExp : Real.exp (-t * (i : ℝ) / 4) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hProd := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) i)
      nlinarith only [hProd]
    have hRadius' : Real.sqrt ((i : ℝ) + 1) * ‖filteredHighDerivativeKernel E F t h q i z‖ ≤ 2 * G := by
      calc
        _ ≤ 2 * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h * Real.exp (-t * (i : ℝ) / 4) := hRadius
        _ ≤ 2 * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h * 1 :=
          mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = 2 * G := by dsimp only [G]; ring
    calc
      _ = B * (Real.sqrt ((i : ℝ) + 1) * ‖filteredHighDerivativeKernel E F t h q i z‖) := by ring
      _ ≤ B * (2 * G) := mul_le_mul_of_nonneg_left hRadius' hB.le
      _ ≤ _ := by
        have hSqrt : 0 ≤ 2 * Real.sqrt (32 * (h : ℝ)) * G := by positivity
        dsimp only [G, shortKernelCircleScale] at *
        nlinarith only [hSqrt]
  · have hVar := filtered_high_kernel_square_sum E F D ht htSmall hR hℓ hStep hq hqh hS hSlope hScale z hz
    calc
      _ = 2 * (∑ i ∈ D, ‖filteredHighDerivativeKernel E F t h q i z‖ ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * V ^ 2 := mul_le_mul_of_nonneg_left hVar (by norm_num)
      _ ≤ (2 * V) ^ 2 := by nlinarith only [sq_nonneg V]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hVBound 2

end KacFiniteMomentLimitSet
