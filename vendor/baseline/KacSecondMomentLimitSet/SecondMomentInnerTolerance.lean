import KacSecondMomentLimitSet.SecondMomentForwardCoreComparisonAE
import KacSecondMomentLimitSet.GaussianSignedCoreLaw
import KacSecondMomentLimitSet.SecondMomentForwardInitialAE
import KacSecondMomentLimitSet.ForwardRootPartition
import KacSecondMomentLimitSet.SecondMomentDyadicEndpointAE
import KacSecondMomentLimitSet.EndpointCoreCover
import KacSecondMomentLimitSet.DyadicRootCountTolerance

set_option autoImplicit false

open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 7000000 in
theorem second_moment_inner_tolerance_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop,
      |normalizedRootCount ξ (Icc (-1) 1) n - 1 / Real.pi| ≤ ε := by
  classical
  have hSmall : 0 < ε / 32 := by positivity
  have hEdgeSmall : 0 < ε / 16 := by positivity
  obtain ⟨m₀, Q, hQ, hFirst, hGaussian, hCore⟩ := second_moment_forward_core_comparison_ae hM hMean hSecond hSmall
  letI : IsProbabilityMeasure Q := hQ
  let P := Measure.infinitePi (fun _ : ℕ => Q)
  have hX := geometricOriginalPath_preserving hFirst m₀
  have hG := geometricGaussianPath_preserving hGaussian m₀
  have hInitial := second_moment_forward_initial_tanh_ae hM hMean hSecond kacBinaryPhase kacBinaryPhase_abs hEdgeSmall
  have hEnd := second_moment_power_endpoint_ae hM hMean hSecond (by norm_num : (0 : ℝ) < 3) hEdgeSmall
  have hCoupled : ∀ᵐ sample ∂ P, ∀ᶠ n : ℕ in atTop,
      |normalizedRootCount (geometricOriginalPath m₀ sample) (Icc (-1) 1) n - 1 / Real.pi| ≤ ε := by
    filter_upwards [hCore, hX.quasiMeasurePreserving.ae hInitial, hX.quasiMeasurePreserving.ae hEnd,
      hG.quasiMeasurePreserving.ae gaussian_signed_core_count_law_ae,
      hX.quasiMeasurePreserving.ae (ae_iidCoefficient_exists_ne_zero_of_secondMoment hSecond)]
      with sample hCoreSample hInitialSample hEndSample hGaussLaw hNZ
    let ξ := geometricOriginalPath m₀ sample
    let g := geometricGaussianPath m₀ sample
    let Gcount (b : ℕ) : ℝ :=
      (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b)) (secondMomentCoreEndpoint (dyadicLogScale b))
        (signedKacCoefficients 1 g) : ℝ) +
      (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b)) (secondMomentCoreEndpoint (dyadicLogScale b))
        (signedKacCoefficients (-1) g) : ℝ)
    have hGLimit : Tendsto (fun b => Gcount b / dyadicLogScale b) atTop (𝓝 (1 / Real.pi)) := hGaussLaw
    have hGClose : ∀ᶠ b : ℕ in atTop, |Gcount b / dyadicLogScale b - 1 / Real.pi| ≤ ε / 16 := by
      filter_upwards [hGLimit.eventually (Metric.ball_mem_nhds _ hEdgeSmall)] with b hb
      exact (show |Gcount b / dyadicLogScale b - 1 / Real.pi| < ε / 16 from hb).le
    obtain ⟨j₀, hj₀⟩ := hNZ
    have hLeftTop : Tendsto (fun b : ℕ => 3 * Real.log (dyadicLogScale b)) atTop atTop :=
      (Real.tendsto_log_atTop.comp dyadicLogScale_tendsto).const_mul_atTop (by norm_num : (0 : ℝ) < 3)
    have hCountError : ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
        |(realRootCount (kacPolynomial ξ n) (Icc (-1) 1) : ℝ) - (1 / Real.pi) * dyadicLogScale b| ≤
          (ε / 2) * dyadicLogScale b + 2 := by
      filter_upwards [hCoreSample, hInitialSample, hEndSample, hGClose, secondMomentCore_endpoint_cover,
        eventually_on_dyadic_blocks (eventually_ge_atTop j₀),
        dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
        hLeftTop.eventually (eventually_gt_atTop (0 : ℝ))] with b hCoreB hInitialB hEndB hGaussB hCover hDegrees hT hL
      intro n hn
      let T := dyadicLogScale b
      let L := 3 * Real.log T
      let R := secondMomentCoreEndpoint T
      let Core := signedPolynomialWindowCount ξ n L R
      let GP := (gaussianIntervalZeroCount L R (signedKacCoefficients 1 g) : ℝ)
      let GN := (gaussianIntervalZeroCount L R (signedKacCoefficients (-1) g) : ℝ)
      have hPos := hCoreB n hn false
      have hNeg := hCoreB n hn true
      simp only [rowSign, Bool.false_eq_true, ↓reduceIte] at hPos hNeg
      change |(realRootCount (kacPolynomial (signedKacCoefficients 1 ξ) n)
        (Icc (Real.tanh L) (Real.tanh R)) : ℝ) - GP| ≤ (ε / 32) * T + 1 at hPos
      change |(realRootCount (kacPolynomial (signedKacCoefficients (-1) ξ) n)
        (Icc (Real.tanh L) (Real.tanh R)) : ℝ) - GN| ≤ (ε / 32) * T + 1 at hNeg
      have hCoreError : |Core - Gcount b| ≤ (ε / 16) * T + 2 := by
        calc
          _ = |((realRootCount (kacPolynomial (signedKacCoefficients 1 ξ) n)
              (Icc (Real.tanh L) (Real.tanh R)) : ℝ) - GP) +
            ((realRootCount (kacPolynomial (signedKacCoefficients (-1) ξ) n)
              (Icc (Real.tanh L) (Real.tanh R)) : ℝ) - GN)| := by
                congr 1
                dsimp only [Core, signedPolynomialWindowCount, Gcount, GP, GN, L, R, T]
                ring
          _ ≤ |(realRootCount (kacPolynomial (signedKacCoefficients 1 ξ) n)
              (Icc (Real.tanh L) (Real.tanh R)) : ℝ) - GP| +
            |(realRootCount (kacPolynomial (signedKacCoefficients (-1) ξ) n)
              (Icc (Real.tanh L) (Real.tanh R)) : ℝ) - GN| := abs_add_le _ _
          _ ≤ _ := by linarith only [hPos, hNeg]
      have hGaussError : |Gcount b - (1 / Real.pi) * T| ≤ (ε / 16) * T := by
        have hIdentity : Gcount b / T - 1 / Real.pi = (Gcount b - (1 / Real.pi) * T) / T := by
          rw [sub_div, mul_div_cancel_right₀ _ (show T ≠ 0 from ne_of_gt hT)]
        change |Gcount b / T - 1 / Real.pi| ≤ ε / 16 at hGaussB
        rw [hIdentity, abs_div, abs_of_pos hT] at hGaussB
        exact (div_le_iff₀ hT).mp hGaussB
      have hCoreTotal : |Core - (1 / Real.pi) * T| ≤ (ε / 8) * T + 2 := by
        calc
          _ = |(Core - Gcount b) + (Gcount b - (1 / Real.pi) * T)| := by congr 1; ring
          _ ≤ |Core - Gcount b| + |Gcount b - (1 / Real.pi) * T| := abs_add_le _ _
          _ ≤ _ := by linarith only [hCoreError, hGaussError]
      have hLeft : forwardSignedRootCount ξ n (Icc 0 (Real.tanh L)) ≤ (ε / 16) * T := by
        simpa only [forwardSignedRootCount_binary_sum] using hInitialB n hn
      have hRight : forwardSignedRootCount ξ n (Icc (Real.tanh R) 1) ≤ (ε / 8) * T := by
        apply (forwardSignedRootCount_mono ξ n hCover).trans
        rw [forwardSignedRootCount_rowSign_sum]
        have hEP := hEndB n hn false false
        have hEN := hEndB n hn false true
        change (realRootCount (kacPolynomial (signedKacCoefficients (rowSign false) ξ) n)
          (Icc (1 - T ^ (3 : ℝ) / (2 : ℝ) ^ b) 1) : ℝ) ≤ (ε / 16) * T at hEP
        change (realRootCount (kacPolynomial (signedKacCoefficients (rowSign true) ξ) n)
          (Icc (1 - T ^ (3 : ℝ) / (2 : ℝ) ^ b) 1) : ℝ) ≤ (ε / 16) * T at hEN
        linarith only [hEP, hEN]
      have hP : kacPolynomial ξ n ≠ 0 := kacPolynomial_ne_zero ⟨j₀, hDegrees n hn, hj₀⟩
      have hN : kacPolynomial (alternatingKacCoefficients ξ) n ≠ 0 :=
        kacPolynomial_signed_ne_zero (hDegrees n hn) hj₀ (by norm_num : (-1 : ℝ) ≠ 0)
      have hLower := signed_core_count_le_inner hP hN (R := R) hL
      have hUpper := innerRootCount_three_part_upper ξ n L R
      have hError := abs_le.mp hCoreTotal
      have hNonneg : 0 ≤ ε * T := mul_nonneg hε.le hT.le
      exact abs_le.mpr ⟨by linarith only [hError.1, hLower, hNonneg],
        by linarith only [hError.2, hUpper, hLeft, hRight, hNonneg]⟩
    have hNormalized := normalized_abs_of_dyadic_count_error (show 0 < ε / 2 by positivity)
      (by norm_num : (0 : ℝ) ≤ 2) hCountError
    filter_upwards [hNormalized] with n hn
    change |(realRootCount (kacPolynomial ξ n) (Icc (-1) 1) : ℝ) / Real.log (n : ℝ) - 1 / Real.pi| ≤ ε
    linarith only [hn]
  have hMeas (n : ℕ) : MeasurableSet {ξ : ℕ → ℝ |
      |normalizedRootCount ξ (Icc (-1) 1) n - 1 / Real.pi| ≤ ε} :=
    measurableSet_le (((measurable_normalizedRootCount_Icc n (-1) 1).sub_const (1 / Real.pi)).abs) measurable_const
  have hSet : MeasurableSet {ξ : ℕ → ℝ | ∀ᶠ n : ℕ in atTop,
      |normalizedRootCount ξ (Icc (-1) 1) n - 1 / Real.pi| ≤ ε} := by
    have hIdentity : {ξ : ℕ → ℝ | ∀ᶠ n : ℕ in atTop, |normalizedRootCount ξ (Icc (-1) 1) n - 1 / Real.pi| ≤ ε} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {ξ : ℕ → ℝ | |normalizedRootCount ξ (Icc (-1) 1) n - 1 / Real.pi| ≤ ε} := by
      ext ξ
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, eventually_atTop]
    rw [hIdentity]
    exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ => hMeas n)))
  have hPush := (ae_map_iff hX.measurable.aemeasurable hSet).mpr hCoupled
  rwa [hX.map_eq] at hPush

end KacSecondMomentLimitSet
