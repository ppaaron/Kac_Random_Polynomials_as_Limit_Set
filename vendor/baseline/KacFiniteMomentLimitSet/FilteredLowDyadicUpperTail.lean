import KacFiniteMomentLimitSet.FilteredLowRadiusTail
import KacFiniteMomentLimitSet.PhysicalDyadicBlocks

set_option autoImplicit false

open KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem filtered_low_upper_block_radius
    (E F D : Finset ℕ) {t R ℓ H : ℝ} (ht : 0 < t) (htOne : t ≤ 1)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    (hH : 1 ≤ H) {q : ℕ} (hOrder : 2 * (q : ℝ) ≤ H)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (H / 8))
    {u k : ℕ} (hLo : 1 ≤ t * (2 : ℝ) ^ u) (hD : D ⊆ physicalDyadicBlock k)
    (hUpper : ∀ i ∈ D, 16 * (2 : ℝ) ^ u * H ≤ (i : ℝ)) :
    ∀ i ∈ D, Real.sqrt ((i : ℝ) + 1) * |filteredNormalizedDerivativeWeight E F t q i| ≤
      4 * Real.exp (-H) * Real.exp (-|(k : ℝ) - (u : ℝ)| / 16) := by
  intro i hi
  have hH₀ : 0 ≤ H := by linarith only [hH]
  have hPowPos : 0 < (2 : ℝ) ^ u := by positivity
  have hTI : 16 * H ≤ t * (i : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left (hUpper i hi) ht.le
    have h₂ := mul_le_mul_of_nonneg_right hLo (show 0 ≤ 16 * H by positivity)
    nlinarith only [h₁, h₂]
  have hiBlock := Finset.mem_Ico.mp (hD hi)
  have hIHi : (i : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hiBlock.2
  have hILo : (2 : ℝ) ^ k ≤ (i : ℝ) := by exact_mod_cast hiBlock.1
  have hKU : u ≤ k := by
    by_contra h
    have hK : k + 1 ≤ u := by omega
    have hPow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ u := pow_le_pow_right₀ (by norm_num) hK
    have hMul := mul_le_mul_of_nonneg_left hH hPowPos.le
    have hILo' := hUpper i hi
    nlinarith only [hPow, hIHi, hMul, hILo', hPowPos]
  have hPowers : (2 : ℝ) ^ (k - u) ≤ t * (i : ℝ) := by
    calc
      _ = 1 * (2 : ℝ) ^ (k - u) := by ring
      _ ≤ (t * (2 : ℝ) ^ u) * (2 : ℝ) ^ (k - u) :=
        mul_le_mul_of_nonneg_right hLo (by positivity)
      _ = t * (2 : ℝ) ^ k := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hKU]
      _ ≤ _ := mul_le_mul_of_nonneg_left hILo ht.le
  have hNatPower : ((k - u : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k - u) := by
    exact_mod_cast (Nat.le_of_lt (k - u).lt_two_pow_self)
  have hDistance : |(k : ℝ) - (u : ℝ)| ≤ t * (i : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hKU))]
    rw [← Nat.cast_sub hKU]
    exact hNatPower.trans hPowers
  have hLow := filtered_low_weight_radius_large_index E F ht htOne hR hℓ hStep hH₀ hOrder hS hSlope hScale i
    (by nlinarith only [hTI, hH₀])
  have hExp : -t * (i : ℝ) / 8 ≤ -H + (-|(k : ℝ) - (u : ℝ)| / 16) := by
    nlinarith only [hTI, hDistance]
  calc
    _ ≤ 4 * Real.exp (-t * (i : ℝ) / 8) := hLow
    _ ≤ 4 * Real.exp (-H + (-|(k : ℝ) - (u : ℝ)| / 16)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)
    _ = _ := by rw [Real.exp_add]; ring

end KacFiniteMomentLimitSet
