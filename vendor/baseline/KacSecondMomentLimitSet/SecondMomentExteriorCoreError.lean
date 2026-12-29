import KacSecondMomentLimitSet.SecondMomentExteriorPartition
import KacSecondMomentLimitSet.EndpointCoreCover
import KacFiniteMomentLimitSet.ExteriorCoreError

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_exterior_core_error_ae {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2^b) (2*2^b),
        |(realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ)-reversedSignedRootCount ξ n
          (Icc (Real.tanh (3*Real.log (dyadicLogScale b)))
            (Real.tanh (3*Real.log (dyadicLogScale b)+(secondMomentCoreCellCount (dyadicLogScale b) : ℝ))))| ≤ ε*dyadicLogScale b := by
  have hQuarter : 0 < ε/4 := by positivity
  have hInitial := second_moment_initial_tanh_ae hM hMean hSecond kacBinaryPhase kacBinaryPhase_abs (ε/4) hQuarter
  have hEndpoint := second_moment_power_endpoint_ae hM hMean hSecond (by norm_num : (0 : ℝ) < 3) hQuarter
  filter_upwards [hInitial,hEndpoint,ae_iidCoefficient_exists_ne_zero_of_secondMoment hSecond] with ξ hInitial hEndpoint hNZ
  obtain ⟨j₀,hj₀⟩ := hNZ
  filter_upwards [hInitial,hEndpoint,secondMomentCore_endpoint_cover,
    eventually_on_dyadic_blocks (eventually_ge_atTop j₀),
    dyadicLogScale_tendsto.eventually (eventually_gt_atTop (1 : ℝ))] with b hInitial hEndpoint hCover hDegree hT
  intro n hn
  let T := dyadicLogScale b
  let a := 3*Real.log T
  let r := a+(secondMomentCoreCellCount T : ℝ)
  have hLeft : reversedSignedRootCount ξ n (Icc 0 (Real.tanh a)) ≤ (ε/4)*T := by
    simpa only [sum_binary_reversed_root_counts] using hInitial n hn
  have hRight : reversedSignedRootCount ξ n (Icc (Real.tanh r) 1) ≤ (ε/2)*T := by
    apply (reversedSignedRootCount_mono ξ n hCover).trans
    rw [reversedSignedRootCount_eq_sum_rowSigns]
    have hPos := hEndpoint n hn true false
    have hNeg := hEndpoint n hn true true
    linarith only [hPos,hNeg]
  have hParts := exteriorRootCount_three_part_upper ξ n a r
  have hLower := reversedSignedRootCount_core_le_exterior (hDegree n hn) hj₀
    (a := a) (r := r) (by dsimp only [a,T]; exact mul_pos (by norm_num) (Real.log_pos hT))
  rw [abs_of_nonneg (sub_nonneg.mpr hLower)]
  have hNonneg : 0 ≤ ε*T := mul_nonneg hε.le (zero_lt_one.trans hT).le
  dsimp only [T] at hLeft hRight hNonneg
  linarith only [hParts,hLeft,hRight,hNonneg]

end KacSecondMomentLimitSet
