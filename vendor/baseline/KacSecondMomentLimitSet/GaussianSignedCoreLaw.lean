import KacSecondMomentLimitSet.CoreUnitWindow
import KacLimitSet2611.GaussianForwardSignedLaw
import KacLimitSet2611.GaussianCoreShiftLaw
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def secondMomentCoreEndpoint (T : ℝ) : ℝ :=
  3 * Real.log T + (secondMomentCoreCellCount T : ℝ)

theorem secondMomentCoreEndpoint_div_tendsto :
    Tendsto (fun T : ℝ => secondMomentCoreEndpoint T / T) atTop (𝓝 (1 / 2)) := by
  have hLog : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hh := (hLog.const_mul 3).add secondMomentCoreCellCount_div_tendsto
  simpa only [secondMomentCoreEndpoint, add_div, mul_div_assoc, mul_zero, zero_add] using hh

theorem secondMomentCoreEndpoint_tendsto : Tendsto secondMomentCoreEndpoint atTop atTop := by
  have hBound : ∀ᶠ T : ℝ in atTop, T / 4 ≤ secondMomentCoreEndpoint T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), secondMomentCoreEndpoint_div_tendsto.eventually
      (eventually_ge_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with T hT hRatio
    have hh := (le_div_iff₀ hT).mp hRatio
    linarith only [hh]
  exact tendsto_atTop_mono' atTop hBound (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))

theorem gaussian_centered_radius_count_law (r : ℝ → ℝ) (hTop : Tendsto r atTop atTop)
    {c : ℝ} (hRatio : Tendsto (fun T => r T / T) atTop (𝓝 c)) :
    ∀ᵐ g ∂gaussianCoefficientMeasure,
      Tendsto (fun T : ℝ => (gaussianIntervalZeroCount (-r T) (r T) g : ℝ) / T)
        atTop (𝓝 ((1 / Real.pi) * (2 * c))) := by
  filter_upwards [ae_gaussianCenteredZeroCount_strong_law] with g hg
  have hLength := hTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hResult := (hg.comp hLength).mul (hRatio.const_mul 2)
  apply hResult.congr'
  filter_upwards [hTop.eventually (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℝ)] with T hR hT
  change (gaussianCenteredZeroCount (2 * r T) g : ℝ) / (2 * r T) * (2 * (r T / T)) = _
  rw [gaussianCenteredZeroCount, show 2 * r T / 2 = r T by ring]
  field_simp

theorem gaussian_signed_window_count_eq_strip_ae :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ a b : ℝ, 0 < a →
      gaussianIntervalZeroCount a b (signedKacCoefficients 1 g) +
        gaussianIntervalZeroCount a b (signedKacCoefficients (-1) g) = gaussianSymmetricStripCount a b g := by
  filter_upwards [ae_gaussianRegularProcess_signed (σ := 1) (by norm_num),
    ae_gaussianRegularProcess_signed (σ := -1) (by norm_num)] with g hPos hNeg
  simp only [one_mul] at hPos
  simp only [neg_one_mul] at hNeg
  intro a b ha
  have hFinPos : {u | u ∈ Icc a b ∧ gaussianRegularProcess u g = 0}.Finite := gaussianIntervalZeroCount_finite a b g
  have hFinNeg : {u | u ∈ Icc a b ∧ gaussianRegularProcess (-u) g = 0}.Finite := by
    simpa only [← hNeg] using gaussianIntervalZeroCount_finite a b (signedKacCoefficients (-1) g)
  unfold gaussianIntervalZeroCount gaussianSymmetricStripCount
  simp only [hPos, hNeg]
  exact (ncard_zeroSet_two_signed_intervals ha hFinPos hFinNeg).symm

theorem gaussian_signed_core_count_law_ae :
    ∀ᵐ g ∂gaussianCoefficientMeasure,
      Tendsto (fun b : ℕ =>
        ((gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b)) (secondMomentCoreEndpoint (dyadicLogScale b))
            (signedKacCoefficients 1 g) : ℝ) +
          (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b)) (secondMomentCoreEndpoint (dyadicLogScale b))
            (signedKacCoefficients (-1) g) : ℝ)) / dyadicLogScale b) atTop (𝓝 (1 / Real.pi)) := by
  have hLeftTop : Tendsto (fun T : ℝ => 3 * Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  have hLeftRatio : Tendsto (fun T : ℝ => (3 * Real.log T) / T) atTop (𝓝 0) := by
    have hLog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one, mul_zero, mul_div_assoc] using hLog.const_mul 3
  have hLeft := gaussian_centered_radius_count_law (fun T => 3 * Real.log T) hLeftTop hLeftRatio
  have hRight := gaussian_centered_radius_count_law secondMomentCoreEndpoint secondMomentCoreEndpoint_tendsto secondMomentCoreEndpoint_div_tendsto
  filter_upwards [hLeft, hRight, gaussian_signed_window_count_eq_strip_ae] with g hL hR hEq
  simp only [mul_zero, zero_mul] at hL
  norm_num only [mul_one, mul_one_div, div_self (by norm_num : (2 : ℝ) ≠ 0)] at hR
  have hLaw : Tendsto (fun T : ℝ => (gaussianSymmetricStripCount (3 * Real.log T) (secondMomentCoreEndpoint T) g : ℝ) / T)
      atTop (𝓝 (1 / Real.pi)) := by
    have hLower := hR.sub hL
    simp only [sub_zero] at hLower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hR
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hh := gaussianCenteredCount_le_strip_add_center (a := 3 * Real.log T) (b := secondMomentCoreEndpoint T) le_rfl g
      have hCast := Nat.cast_le (α := ℝ).mpr hh
      push_cast at hCast
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hT.le
      linarith only [hCast]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have ha : 0 ≤ 3 * Real.log T := mul_nonneg (by norm_num) (Real.log_nonneg hT)
      have hab : 3 * Real.log T ≤ secondMomentCoreEndpoint T := le_add_of_nonneg_right (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (gaussianSymmetricStripCount_le_centered ha hab g)) (zero_le_one.trans hT)
  apply (hLaw.comp dyadicLogScale_tendsto).congr'
  filter_upwards [(hLeftTop.comp dyadicLogScale_tendsto).eventually (eventually_gt_atTop (0 : ℝ))] with b hb
  simp only [Function.comp_apply] at hb ⊢
  rw [← hEq _ _ hb, Nat.cast_add]

end KacSecondMomentLimitSet
