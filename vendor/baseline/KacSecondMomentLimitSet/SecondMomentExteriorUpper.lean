import KacSecondMomentLimitSet.SecondMomentExteriorPartition
import KacSecondMomentLimitSet.EndpointCoreCover
import KacFiniteMomentLimitSet.DyadicBlockLifting
import KacFiniteMomentLimitSet.FiniteMomentReduction

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem second_moment_exterior_upper_control
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ExteriorUpperControl ν := by
  intro ε hε
  have hQuarter : 0 < ε / 4 := by positivity
  have hInitial := second_moment_initial_tanh_ae hM hMean hSecond kacBinaryPhase kacBinaryPhase_abs (ε / 4) hQuarter
  have hCore := second_moment_reversed_core_ae_upper hM hMean hSecond hQuarter
  have hEndpoint := second_moment_power_endpoint_ae hM hMean hSecond (by norm_num : (0 : ℝ) < 3) hQuarter
  filter_upwards [hInitial, hCore, hEndpoint] with ξ hInitial hCore hEndpoint
  apply normalized_upper_of_dyadic_count_upper
    (x := fun n => (realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ))
    (show 0 ≤ Cstar + ε by linarith only [Cstar_pos, hε])
  filter_upwards [hInitial, hCore, hEndpoint, secondMomentCore_endpoint_cover] with b hInitial hCore hEndpoint hCover
  intro n hn
  let T := dyadicLogScale b
  let L := 3 * Real.log T
  let R := L + (secondMomentCoreCellCount T : ℝ)
  have hParts := exteriorRootCount_three_part_upper ξ n L R
  have hLeft : reversedSignedRootCount ξ n (Icc 0 (Real.tanh L)) ≤ (ε / 4) * T := by
    simpa only [sum_binary_reversed_root_counts] using hInitial n hn
  have hMiddle : reversedSignedRootCount ξ n (Icc (Real.tanh L) (Real.tanh R)) ≤
      (kacCriticalLevel + ε / 4) * T := by
    rw [← signedPolynomialWindowCount_reverse]
    exact hCore n hn
  have hRight : reversedSignedRootCount ξ n (Icc (Real.tanh R) 1) ≤ (ε / 2) * T := by
    apply (reversedSignedRootCount_mono ξ n hCover).trans
    rw [reversedSignedRootCount_eq_sum_rowSigns]
    have hPos := hEndpoint n hn true false
    have hNeg := hEndpoint n hn true true
    linarith only [hPos, hNeg]
  dsimp only [Cstar]
  linarith only [hParts, hLeft, hMiddle, hRight]

end KacSecondMomentLimitSet
