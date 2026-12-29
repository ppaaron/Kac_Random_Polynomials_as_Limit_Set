import KacSecondMomentLimitSet.SecondMomentProfileRoundRecurrence
import KacSecondMomentLimitSet.SecondMomentGuardedRoundCounts
import KacSecondMomentLimitSet.SecondMomentRoundExteriorAssembly
import KacSecondMomentLimitSet.ProfileRoundAccuracyBudget
import KacSecondMomentLimitSet.RoundNormalizedRootCount
import KacSecondMomentLimitSet.SubcriticalProfileDensity

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem second_moment_exterior_frequently_near {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {a ε : ℝ} (ha : 0 < a) (ha₁ : a < kacCriticalLevel) (hε : 0 < ε) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ᶠ n : ℕ in atTop,
      |normalizedRootCount ξ {x | 1 < |x|} n-a| < ε := by
  obtain ⟨c,s,hac,hc,hs,hTilt,hJ,hJ₁⟩ := exists_subcritical_profile_density ha₁
  let κ : ℝ := 7/8
  let ρ : ℝ := 1/2000
  let τ : ℝ := ε/16
  let ε₀ : ℝ := ε/16
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hκ : 3/4 < κ := by norm_num [κ]
  have hκ₁ : κ < 1 := by norm_num [κ]
  have hκ₀ : 0 < κ := by norm_num [κ]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρ₁ : ρ ≤ 1/16 := by norm_num [ρ]
  obtain ⟨r,hr,hr₁,hRec⟩ := second_moment_profile_round_recurrence hM hMean hSecond hs hTilt hJ hJ₁ hτ hκ hκ₁ hρ hρ₁
  have hCounts := second_moment_guarded_round_counts hM hSecond (c := c) (τ := τ) (r := r) hκ₀ hρ₁
  obtain ⟨δ,hδ,hAssembly⟩ := second_moment_round_exterior_assembly hM hMean hSecond hε₀
  have hGap := (profile_band_gap_fraction_zero hκ₁).eventually (eventually_lt_nhds hδ)
  have hCover := (profile_density_coverage_limit hκ₁ c).eventually (eventually_gt_nhds hac)
  obtain ⟨L,hRecL,hCountsL,hGapL,hCoverL,hL₁⟩ :=
    (hRec.and (hCounts.and (hGap.and (hCover.and (eventually_ge_atTop (1 : ℝ)))))).exists
  let S := profileBandStep κ L
  let R := profileBandGuard κ L
  let w : ℝ := ((1/2)*Real.log 2)*(S : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hS : 1 ≤ S := profile_band_step_pos hL.le
  have hR : 1 ≤ R := profile_band_guard_lower hL.le
  have hw : 0 < w := by dsimp only [w]; positivity
  have hWidth : 2*R+L ≤ w := profile_band_step_width κ L
  have hLw : L ≤ w := by linarith only [hWidth,hR]
  have hGapWidth : L < w := by linarith only [hWidth,hR]
  have hSlack : τ*L/w+2*ε₀ < ε := by
    have hRatio : τ*L/w ≤ τ := (div_le_iff₀ hw).mpr (mul_le_mul_of_nonneg_left hLw hτ.le)
    dsimp only [τ,ε₀] at *
    linarith only [hRatio,hε]
  have hAccuracy := profile_round_accuracy_budget hS ha hc hL hCoverL hSlack
  let B (j : ℕ) := profileRoundBandCount S (dyadicLogScale j)
  let m (j : ℕ) := profileTargetHighCount S a c L (dyadicLogScale j)
  let p (j : ℕ) : Fin (B j) → Bool := prefixProfilePattern (B j) (m j)
  have hFrequent := hRecL p
  have hRaw := hAssembly S hS R L c τ (zero_lt_one.trans_le hR) hGapWidth hGapL
  filter_upwards [hFrequent,hCountsL,hRaw] with ξ hFreq hCountsξ hRawξ
  have hGood : ∀ᶠ j : ℕ in atTop, ∀ i : Fin (2^j),
      GuardedFreshRow ν c τ κ ρ r L (profileRoundFirstIndex (dyadicLogScale j)) (B j)
        (3*2^j+i.val) (2*2^j) (p j) ξ →
      |normalizedRootCount ξ {x | 1 < |x|} (3*2^j+i.val)-a| < ε := by
    filter_upwards [hCountsξ,hRawξ,dyadicLogScale_tendsto.eventually hAccuracy,
      dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with j hCountsJ hRawJ hAccuracyJ hT
    intro i hRow
    let n := 3*2^j+i.val
    have hn : n ∈ Finset.Ico (3*2^j) (4*2^j) := by
      have hi := i.isLt
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have hProfile := hCountsJ n hn (p j) hRow
    have hRawCount := hRawJ n hn (m j) (profile_target_high_count_le S a c L _) hProfile
    apply normalized_root_count_near_round_target ha.le hε hT hn hRawCount
    simpa only [dyadic_profile_round_scale_succ] using hAccuracyJ
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j,hj,hGoodJ,hjN⟩ := (hFreq.and_eventually (hGood.and (eventually_ge_atTop N))).exists
  obtain ⟨i,hRow⟩ := hj
  have hPow := j.lt_two_pow_self
  refine ⟨3*2^j+i.val,by omega,hGoodJ i hRow⟩

end KacSecondMomentLimitSet
