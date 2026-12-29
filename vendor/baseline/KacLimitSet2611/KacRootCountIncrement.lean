import KacLimitSet2611.GaussianDegreeCountIncrement
import KacLimitSet2611.LogCountIncrementTransfer
import KacLimitSet2611.KacFiniteExponentialMomentLimits

/-! Proposition 4.3. Compare consecutive degrees on one coupled Gaussian
array and then transfer the conclusion to the original iid sample. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem iidKac_exterior_raw_increment_div_log_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, Tendsto (fun n : ℕ =>
      ((realRootCount (kacPolynomial ξ (n+1)) {x | 1 < |x|}:ℝ)-
        (realRootCount (kacPolynomial ξ n) {x | 1 < |x|}:ℝ))/Real.log (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨m,hm,X,G,hX,hG,_hI,hE,hO,hMain⟩ :=
    exists_kac_exterior_window_coupling_of_exponential_moment hExp hme hsq
  let a := kacMainWindowStart (15/16)
  let b := gaussianFiniteCoreEndpoint
  let F (n : ℕ) (ξ : ℕ → ℝ) : ℝ :=
    (realRootCount (kacPolynomial ξ n) {x | 1 < |x|}:ℝ)
  have hF (n : ℕ) : Measurable (F n) :=
    (Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
      (measurable_realRootCount_kacPolynomial_exterior n)
  have hstep : ∀ᵐ ω ∂m, Tendsto
      (fun n : ℕ => (F (n+1) (X ω)-F n (X ω))/Real.log (n:ℝ)) atTop (𝓝 0) := by
    have hGstep := hG.quasiMeasurePreserving.ae
      (ae_gaussianDegreeExterior_count_increment (κ:=27/32) (β:=15/16)
        (by norm_num) (by norm_num) (by norm_num))
    have ha : ∀ᶠ n : ℕ in atTop, 0<a n :=
      (eventually_kacMainWindowStart_lt_coreEndpoint (β:=15/16) (by norm_num)).mono
        (fun _ h => h.1)
    filter_upwards [hGstep,hE,hO,hMain] with ω hGω he ho hh
    let A (n : ℕ) := F n (X ω)
    let B (n : ℕ) := (gaussianDegreeExteriorZeroCount n (a n) (b n) (G ω):ℝ)
    let C (n : ℕ) := (kacReciprocalMainCount (X ω) n (a n) (b n):ℝ)
    have hAC := tendsto_kacExterior_sub_main_of_origin_and_endpoints ha ho he
    change Tendsto (fun n => A n/Real.log (n:ℝ)-C n/Real.log (n:ℝ)) atTop (𝓝 0) at hAC
    change Tendsto (fun n => C n/Real.log (n:ℝ)-B n/Real.log (n:ℝ)) atTop (𝓝 0) at hh
    have h := hAC.add hh
    rw [zero_add] at h
    have hcomp : Tendsto (fun n => A n/Real.log (n:ℝ)-B n/Real.log (n:ℝ)) atTop (𝓝 0) := by
      refine h.congr (fun n => ?_)
      ring
    exact tendsto_log_count_increment_transfer hcomp hGω
  have hset : MeasurableSet {ξ : ℕ → ℝ |
      Tendsto (fun n : ℕ => (F (n+1) ξ-F n ξ)/Real.log (n:ℝ)) atTop (𝓝 0)} :=
    measurableSet_tendsto_fun (f:=fun n ξ => (F (n+1) ξ-F n ξ)/Real.log (n:ℝ))
      (fun n => ((hF (n+1)).sub (hF n)).div_const _) (g:=fun _ => 0) measurable_const
  have hp := (ae_map_iff hX.measurable.aemeasurable hset).mpr hstep
  rwa [hX.map_eq] at hp

def KacVanishingRootCountIncrement (ξ : ℕ → ℝ) (A : Set ℝ) : Prop :=
  Tendsto (fun n : ℕ => |(realRootCount (kacPolynomial ξ (n+1)) A:ℝ)-
    (realRootCount (kacPolynomial ξ n) A:ℝ)|/Real.log (n:ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => |normalizedRootCount ξ A (n+1)-normalizedRootCount ξ A n|) atTop (𝓝 0)

private theorem kac_normalized_increment_iff {ξ : ℕ → ℝ} {A : Set ℝ}
    (hUp : IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount ξ A)) :
    Tendsto (fun n : ℕ => ((realRootCount (kacPolynomial ξ (n+1)) A:ℝ)-
      (realRootCount (kacPolynomial ξ n) A:ℝ))/Real.log (n:ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun n : ℕ => normalizedRootCount ξ A (n+1)-normalizedRootCount ξ A n) atTop (𝓝 0) :=
  tendsto_log_count_increment_iff_normalized
    (u:=fun n => (realRootCount (kacPolynomial ξ n) A:ℝ)) (fun _ => Nat.cast_nonneg _) hUp

private theorem kacVanishingRootCountIncrement_of_raw {ξ : ℕ → ℝ} {A : Set ℝ}
    (hUp : IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount ξ A))
    (hR : Tendsto (fun n : ℕ => ((realRootCount (kacPolynomial ξ (n+1)) A:ℝ)-
      (realRootCount (kacPolynomial ξ n) A:ℝ))/Real.log (n:ℝ)) atTop (𝓝 0)) :
    KacVanishingRootCountIncrement ξ A := by
  have hN := (kac_normalized_increment_iff hUp).mp hR
  constructor
  · have h := hR.abs
    rw [abs_zero] at h
    refine h.congr (fun n => ?_)
    rw [abs_div,abs_of_nonneg (Real.log_natCast_nonneg n)]
  · simpa only [abs_zero] using hN.abs

private theorem tendsto_kac_totalNormalized_increment {ξ : ℕ → ℝ}
    (hI : Tendsto (normalizedRootCount ξ (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)))
    (hE : Tendsto (fun n : ℕ => normalizedRootCount ξ {x | 1 < |x|} (n+1)-
      normalizedRootCount ξ {x | 1 < |x|} n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => normalizedRootCount ξ univ (n+1)-normalizedRootCount ξ univ n)
      atTop (𝓝 0) := by
  have hIN := ((hI.comp (tendsto_add_atTop_nat 1)).sub hI)
  rw [sub_self] at hIN
  have hT := hIN.add hE
  rw [zero_add] at hT
  apply hT.congr
  intro n
  rw [normalizedRootCount_inner_add_exterior ξ (n+1),normalizedRootCount_inner_add_exterior ξ n]
  dsimp only [Function.comp_apply]
  ring

theorem iidKac_count_increments_of_finite_absolute_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      KacVanishingRootCountIncrement ξ {x | 1 < |x|} ∧ KacVanishingRootCountIncrement ξ univ := by
  filter_upwards [iidKac_exterior_raw_increment_div_log_tendsto_zero hExp hme hsq,
    iidKac_ae_inner_strong_law_of_finite_absolute_exponential_moment hExp hme hsq,
    iidKac_limsup_eq_of_finite_absolute_exponential_moment hExp hme hsq] with ξ hE hI hlim
  have hc : 0<kacCriticalLevel := (div_pos zero_lt_one Real.pi_pos).trans kacCriticalLevel_gt
  have hEup : IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount ξ {x | 1 < |x|}) :=
    isBoundedUnder_le_of_real_limsup_ne_zero (hlim.1.trans_ne hc.ne')
  have hTup : IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount ξ univ) :=
    isBoundedUnder_le_of_real_limsup_ne_zero
      (hlim.2.trans_ne (add_pos (div_pos zero_lt_one Real.pi_pos) hc).ne')
  have hEN := (kac_normalized_increment_iff hEup).mp hE
  have hTN := tendsto_kac_totalNormalized_increment hI hEN
  exact ⟨kacVanishingRootCountIncrement_of_raw hEup hE,
    kacVanishingRootCountIncrement_of_raw hTup ((kac_normalized_increment_iff hTup).mpr hTN)⟩

end KacLimitSet2611
