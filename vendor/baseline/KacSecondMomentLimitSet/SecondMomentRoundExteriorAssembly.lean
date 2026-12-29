import KacSecondMomentLimitSet.SecondMomentSignedCellMassAE
import KacSecondMomentLimitSet.SecondMomentExteriorCoreError
import KacSecondMomentLimitSet.RegularProfileExteriorAssembly
import KacSecondMomentLimitSet.DyadicProfileRoundGeometry

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem second_moment_round_exterior_assembly {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S : ℕ, 1 ≤ S → ∀ R L c τ : ℝ, 0 < R →
      L < ((1/2)*Real.log 2)*(S : ℝ) →
      ((((1/2)*Real.log 2)*(S : ℝ)-L+2)/(2*(((1/2)*Real.log 2)*(S : ℝ)))) < δ →
      ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ j : ℕ in atTop,
        ∀ n ∈ Finset.Ico (3*2^j) (4*2^j), ∀ m ≤ profileRoundBandCount S (dyadicLogScale j),
        RegularSignedRootProfile c τ (profileRoundCoreStart R (dyadicLogScale j))
          (((1/2)*Real.log 2)*(S : ℝ)) L (profileRoundBandCount S (dyadicLogScale j))
          (prefixProfilePattern (profileRoundBandCount S (dyadicLogScale j)) m) ξ n →
        |(realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ)-2*c*L*(m : ℝ)| ≤
          2*τ*L*(profileRoundBandCount S (dyadicLogScale j) : ℝ)+2*ε*dyadicLogScale (j+1) := by
  obtain ⟨δ,hδ,hMass⟩ := second_moment_signed_core_cell_mass_ae hM hMean hSecond hε
  refine ⟨δ,hδ,?_⟩
  intro S hS R L c τ hR hGap hFraction
  have hCore := second_moment_exterior_core_error_ae hM hMean hSecond hε
  have hShift : Tendsto (fun j : ℕ => j+1) atTop atTop := tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have hBudget := (profile_round_gap_budget_div_limit hS R L).eventually (eventually_lt_nhds hFraction)
  filter_upwards [hMass,hCore,ae_iidCoefficient_exists_ne_zero_of_secondMoment hSecond] with ξ hMassξ hCoreξ hNZ
  obtain ⟨j₀,hj₀⟩ := hNZ
  filter_upwards [hShift.eventually hMassξ,hShift.eventually hCoreξ,
    dyadicLogScale_tendsto.eventually hBudget,
    dyadicLogScale_tendsto.eventually (profile_round_head_after_log R (Real.log 2)),
    (profile_round_band_count_tendsto hS |>.comp dyadicLogScale_tendsto).eventually (eventually_ge_atTop 1),
    (dyadicLogScale_tendsto.comp hShift).eventually second_moment_core_cell_count_positive,
    dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),eventually_ge_atTop j₀]
    with j hMassJ hCoreJ hBudgetJ hHead hB hN hT hj
  dsimp only [Function.comp_apply] at hB hN
  intro n hn m hm hProfile
  have hBlock := dyadic_profile_round_degree hn
  have hDegree : j₀ ≤ n := by have hPow := j.lt_two_pow_self; have hLow := (mem_Ico.mp hn).1; omega
  have hA : 3*Real.log (dyadicLogScale (j+1)) ≤ profileRoundCoreStart R (dyadicLogScale j) := by
    simpa only [dyadic_profile_round_scale_succ,profileRoundCoreStart] using hHead
  have hApos : 0 < profileRoundCoreStart R (dyadicLogScale j) := by
    dsimp only [profileRoundCoreStart]
    have hNonneg : 0 ≤ ((1/2)*Real.log 2)*(profileRoundFirstIndex (dyadicLogScale j) : ℝ) := by positivity
    linarith only [hR,hNonneg]
  have hT' : 0 < dyadicLogScale (j+1) := by rw [dyadic_profile_round_scale_succ]; positivity
  have hBudget' : profileRoundGapBudget S R L (dyadicLogScale j) ≤ δ*dyadicLogScale (j+1) := by
    have h := (div_lt_iff₀ hT).mp hBudgetJ
    rw [dyadic_profile_round_scale_succ]
    nlinarith only [h,mul_nonneg hδ.le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
  have hResult := regular_profile_exterior_assembly hA hApos (by positivity : 0 < ((1/2)*Real.log 2)*(S : ℝ))
    hGap (by omega : 0 < profileRoundBandCount S (dyadicLogScale j)) hN hm hDegree hj₀
    (mul_nonneg hε.le hT'.le) (by
      simpa only [profileRoundGapBudget,dyadic_profile_round_scale_succ] using hBudget') hProfile (hCoreJ n hBlock) (hMassJ n hBlock)
  convert hResult using 1 <;> ring

end KacSecondMomentLimitSet
