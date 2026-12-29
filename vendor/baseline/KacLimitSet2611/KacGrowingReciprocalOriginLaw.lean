import KacLimitSet2611.KacOriginBandEpsilonLaw
import KacLimitSet2611.KacOriginBandRootCover
import KacLimitSet2611.KacCompactWindowNegligible
import KacLimitSet2611.KacFiniteStrongApproximationTransfer

/-! The growing reciprocal-origin count is negligible almost surely
under the paper's moment assumptions. This closes the origin input
of the general upper-limit transfer. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem ae_eventually_kacReciprocalOriginCount_div_log_lt
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsecond : (∫ x : ℝ,x^2 ∂ν)=1)
    {β ε : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hε : 0 < ε) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop,
      (kacReciprocalOriginCount ξ n (kacMainWindowStart β n):ℝ)/Real.log (n:ℝ) < ε := by
  obtain ⟨r₀,hBand⟩ := exists_ae_eventually_originBand_count_lt_log hExp hmean hsecond
    hβ hβ₁ (show 0 < ε/4 by positivity)
  let g : ℝ := 65/64
  let u := Real.exp (-(originBandParameter g r₀))
  have hg : 1 < g := by norm_num [g]
  have hg₁ : g ≤ 1+1/64 := by norm_num [g]
  have hu : 0 < u := Real.exp_pos _
  have hu₁ : u < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (originBandParameter_pos (zero_lt_one.trans hg) r₀))
  have hCompact := ae_reversed_punctured_compactCount_div_log_tendsto_zero hExp hsecond hu hu₁
  filter_upwards [hCompact,hBand] with ξ hComp hB
  have hC := hComp.eventually (eventually_le_nhds (show 0 < ε/4 by positivity))
  filter_upwards [hC,hB,eventually_originLastBand_ge hg hβ r₀,
    tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0)] with n hcn hbn hrn hlog
  let A := kacMainWindowStart β n
  let Q := reverseKacCoefficients n ξ
  let S := Finset.Ioc r₀ (originLastBand g A)
  let Y := realRootCount (kacPolynomial Q n) (Icc (-u) u\{0})
  let P := ∑ r∈S,kacLogShortRootCount Q n (originBandParameter g r)
  let N := ∑ r∈S,kacLogShortRootCount (alternatingKacCoefficients Q) n (originBandParameter g r)
  have hA : 0 ≤ A := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hp : (P:ℝ)<(ε/4)*Real.log (n:ℝ) := by
    have h := hbn false
    change (originBandTotalCount (signedExtendedKacRow n false ξ) n g S:ℝ)<_ at h
    simpa only [P,originBandTotalCount,kacLogShortRootCount_extendedRow_eq,Q,
      Bool.false_eq_true,if_false] using h
  have hn : (N:ℝ)<(ε/4)*Real.log (n:ℝ) := by
    have h := hbn true
    change (originBandTotalCount (signedExtendedKacRow n true ξ) n g S:ℝ)<_ at h
    simpa only [N,originBandTotalCount,kacLogShortRootCount_extendedRow_eq,Q,
      if_true] using h
  have hY : (Y:ℝ)≤(ε/4)*Real.log (n:ℝ) := (div_le_iff₀ hlog).mp hcn
  have hBound : (kacReciprocalOriginCount ξ n A:ℝ)≤(Y:ℝ)+(P:ℝ)+(N:ℝ) := by
    have h := kacReciprocalOriginCount_le_compact_add_bands ξ n hA hg hg₁ r₀ hrn
    change kacReciprocalOriginCount ξ n A≤Y+(P+N) at h
    have he : kacReciprocalOriginCount ξ n A≤Y+P+N := h.trans_eq (add_assoc Y P N).symm
    exact_mod_cast he
  apply (div_lt_iff₀ hlog).mpr
  nlinarith only [hBound,hp,hn,hY,mul_pos hε hlog]

theorem ae_kacReciprocalOriginCount_div_log_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsecond : (∫ x : ℝ,x^2 ∂ν)=1)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, Tendsto (fun n : ℕ =>
      (kacReciprocalOriginCount ξ n (kacMainWindowStart β n):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have h := ae_all_iff.mpr (fun k : ℕ => ae_eventually_kacReciprocalOriginCount_div_log_lt
    hExp hmean hsecond hβ hβ₁ (show 0 < 1/((k:ℝ)+1) by positivity))
  filter_upwards [h] with ξ hξ
  apply tendsto_order.2
  constructor
  · intro z hz
    exact Eventually.of_forall (fun n => hz.trans_le
      (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)))
  · intro z hz
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hz
    filter_upwards [hξ k] with n hn
    exact hn.trans hk

theorem iidKac_limsup_eq_of_finiteStrongApproximation
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsecond : (∫ x : ℝ,x^2 ∂ν)=1)
    (hfinite : KacFiniteStrongApproximation ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      limsup (normalizedRootCount ξ {x | 1 < |x|}) atTop=kacCriticalLevel ∧
      limsup (normalizedRootCount ξ univ) atTop=1/Real.pi+kacCriticalLevel :=
  iidKac_limsup_eq_of_finiteStrongApproximation_and_origin hsecond hExp hfinite
    (β:=7/8) (by norm_num) (by norm_num)
    (ae_kacReciprocalOriginCount_div_log_tendsto_zero hExp hmean hsecond (by norm_num) (by norm_num))

end KacLimitSet2611

