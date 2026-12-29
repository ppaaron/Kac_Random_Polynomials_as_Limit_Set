import KacFiniteMomentLimitSet.ReversedRootPartition
import KacFiniteMomentLimitSet.RightTransitionAE
import KacFiniteMomentLimitSet.FiniteMomentLegacyEndpoints
import KacFiniteMomentLimitSet.SparseCoreLeftLimit
import KacFiniteMomentLimitSet.DyadicBlockLifting
import KacFiniteMomentLimitSet.FiniteMomentReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2400000 in
theorem finite_power_exterior_upper_control
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ExteriorUpperControl ν := by
  obtain ⟨q, _hMono, hOne, hTop, _hLoss, _hSmall, hCore⟩ :=
    finite_moment_sparse_core_ae_upper hp hp₁ hM hMean hSecond
      (by norm_num : (3 / 4 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
  let s (b : ℕ) := sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)
  have hLeft := finite_moment_sublinear_tanh_one_event hp hM hMean hSecond
    kacBinaryPhase kacBinaryPhase_abs s (Filter.Eventually.of_forall (fun _ => sparseCoreLeft_nonneg _ _))
    ((sparseCoreLeft_div_tendsto_zero q hOne hTop).comp dyadicLogScale_tendsto)
  have hRight := finite_moment_right_transition_one_event hp hM hMean hSecond kacBinaryPhase kacBinaryPhase_abs
  have hEnd := finite_moment_reciprocal_legacy_endpoint_ae hp hp₁ hM hMean hSecond
  intro ε hε
  have hQuarter : 0 < ε / 4 := by positivity
  filter_upwards [hCore (ε / 4) hQuarter, hLeft, hRight, hEnd] with ξ hC hL hR hE
  apply normalized_upper_of_dyadic_count_upper
    (x := fun n => (realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ))
    (show 0 ≤ Cstar + ε by linarith only [Cstar_pos, hε])
  filter_upwards [hC, hL (ε / 4) hQuarter, hR (ε / 4) hQuarter,
    dyadic_small_of_div_log_tendsto hE hQuarter] with b hC hL hR hE
  intro n hn
  have hParts := exteriorRootCount_four_part_upper ξ n
    (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
    (sparseCoreRight (dyadicLogScale b)) (gaussianFiniteCoreEndpoint n)
  rw [reversedSignedRootCount_core, reversedSignedRootCount_endpoint] at hParts
  have hL' : reversedSignedRootCount ξ n
      (Icc 0 (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))) ≤
      (ε / 4) * dyadicLogScale b := by
    simpa only [sum_binary_reversed_root_counts, s] using hL n hn
  have hR' : reversedSignedRootCount ξ n
      (Icc (Real.tanh (sparseCoreRight (dyadicLogScale b)))
        (Real.tanh (gaussianFiniteCoreEndpoint n))) ≤ (ε / 4) * dyadicLogScale b := by
    simpa only [sum_binary_reversed_root_counts] using hR n hn
  have hCoreN := hC n hn
  have hEndN := hE n hn
  dsimp only [Cstar]
  linarith only [hParts, hL', hR', hCoreN, hEndN]

theorem finite_moment_exterior_upper_control
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) (hM : HasFinitePowerMoment ν) : ExteriorUpperControl ν := by
  obtain ⟨p, hp, hp₁, hMoment⟩ := exists_exponent_between_two_and_three hM
  exact finite_power_exterior_upper_control hp hp₁ hMoment hStd.1 hStd.2

end KacFiniteMomentLimitSet
