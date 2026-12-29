import KacFiniteMomentLimitSet.OutlierAmplitude

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem outlier_card_le_logarithmic_budget {L : ℝ} (hL : 0 < L) (ξ : ℕ → ℝ)
    (J D : Finset ℕ) (hJD : J ⊆ D) (hOut : ∀ i ∈ J, outlierThreshold L i < |ξ i|) :
    (J.card : ℝ) ≤ ∑ i ∈ D, logarithmicOutlierCost L i (ξ i) := by
  have hCard : (J.card : ℝ) ≤ ∑ i ∈ J, (1 + Real.log ((i : ℝ) + 1)) := by
    calc
      _ = ∑ _i ∈ J, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have hLog := Real.log_nonneg (show 1 ≤ (i : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) i])
        linarith only [hLog]
  exact hCard.trans (finite_outlier_weight_sum_le_budget hL ξ J D hJD hOut)

theorem large_scale_extra_holes {B T t m : ℝ} (hB : 0 ≤ B)
    (hT : 4 * B + 18 ≤ T) (ht : 0 < t) (hLargeScale : T ^ 3 ≤ m) (hScale : t * m ≤ 2)
    (J : Finset ℕ) (hJ : (J.card : ℝ) ≤ B * T) :
    2 * J.card + 8 ≤ ⌊t⁻¹⌋₊ := by
  have hTOne : 1 ≤ T := by linarith only [hB, hT]
  have hTPos : 0 ≤ T := zero_le_one.trans hTOne
  have hSquare : 4 * B + 18 ≤ T ^ 2 := by
    have h := mul_nonneg hTPos (sub_nonneg.mpr hTOne)
    nlinarith only [h, hT]
  have hCube := mul_le_mul_of_nonneg_right hSquare hTPos
  have hEighteen := mul_le_mul_of_nonneg_left hTOne (by norm_num : (0 : ℝ) ≤ 18)
  have hBound : 2 * B * T + 8 ≤ m / 2 := by nlinarith only [hCube, hEighteen, hLargeScale]
  have hInv : m / 2 ≤ t⁻¹ := by
    rw [← one_div t]
    apply (le_div_iff₀ ht).mpr
    nlinarith only [hScale]
  apply Nat.le_floor
  push_cast
  nlinarith only [hJ, hBound, hInv]

end KacFiniteMomentLimitSet
