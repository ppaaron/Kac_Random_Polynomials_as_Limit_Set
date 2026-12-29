import KacLimitSet2611.KacGrowingReciprocalOriginLaw
import KacLimitSet2611.KacPowerInnerAndEndpoints
import KacLimitSet2611.KacSlowReciprocalC1
import KacLimitSet2611.KacIidSquareRootPrefix
import KacLimitSet2611.KacLimsupWindowCounts
import KacLimitSet2611.CouplingViaConditionalLaw

/-! Almost-sure exterior and whole-line limsups for i.i.d. coefficients
with a finite absolute exponential moment. The two block couplings share
the same original coefficient path through its conditional law. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

abbrev KacExteriorCouplingSpace :=
  KacBilateralBlockSpace kacSubpowerBlockLength × KacBilateralBlockSpace kacPowerBlockLength

/-- Coupling of the exterior main window to one bilateral Gaussian sequence.
Both omitted windows have vanishing normalized counts. -/
theorem exists_kac_exterior_window_coupling_of_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ (m : Measure KacExteriorCouplingSpace), IsProbabilityMeasure m ∧
      ∃ (X : KacExteriorCouplingSpace → ℕ → ℝ) (G : KacExteriorCouplingSpace → ℤ → ℝ),
        MeasurePreserving X m (iidCoefficientMeasure ν) ∧
        MeasurePreserving G m gaussianBilateralMeasure ∧
        (∀ᵐ ω ∂m, Tendsto (normalizedRootCount (X ω) (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi))) ∧
        (∀ᵐ ω ∂m, Tendsto (fun n : ℕ => (kacEndpointRootCount n (reverseKacCoefficients n (X ω)):ℝ)/
          Real.log (n:ℝ)) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂m, Tendsto (fun n : ℕ => (kacReciprocalOriginCount (X ω) n
          (kacMainWindowStart (15/16) n):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂m, Tendsto (fun n : ℕ =>
          (kacReciprocalMainCount (X ω) n (kacMainWindowStart (15/16) n)
            (gaussianFiniteCoreEndpoint n):ℝ)/Real.log (n:ℝ) -
          (gaussianDegreeExteriorZeroCount n (kacMainWindowStart (15/16) n)
            (gaussianFiniteCoreEndpoint n) (G ω):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0)) := by
  obtain ⟨μs,hμs,Xs,Gs,hXs,hGs,hs⟩ := exists_kacSlowReversePrefixApproximation hExp hmean hsq
  obtain ⟨μp,hμp,Xp,Gp,hXp,hGp,hp⟩ := exists_kacPowerIntervalApproximation hExp hmean hsq
  letI : IsProbabilityMeasure μs := hμs
  letI : IsProbabilityMeasure μp := hμp
  let S := KacBilateralBlockSpace kacSubpowerBlockLength
  let P := KacBilateralBlockSpace kacPowerBlockLength
  have hnonzero := ae_iidCoefficient_exists_ne_zero_of_secondMoment hsq
  have hIE := ae_kac_inner_and_reciprocal_endpoints_of_power_intervals hExp hsq Xp Gp hXp hGp hp
  obtain ⟨A,hA,hpre⟩ := exists_ae_signed_reverse_squareRoot_prefix hExp hmean
  have hpreS : ∀ᵐ ω ∂μs, ∃ B≥0, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1, ∀ σ : ℝ, |σ|=1 →
      |∑ i∈Finset.range k,signedKacCoefficients σ (reverseKacCoefficients n (Xs ω)) i| ≤
        B*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1) := by
    filter_upwards [hXs.quasiMeasurePreserving.ae hpre] with ω hw
    exact ⟨A,hA.le,hw⟩
  have hMain := ae_kacReciprocal_mainWindow_count_comparison_of_C1 Xs Gs hGs hpreS
    (hXs.quasiMeasurePreserving.ae hnonzero)
    (β:=15/16) (by norm_num) (by norm_num) (κ:=27/32) (by norm_num)
    (ae_kacReciprocalMainC1Approximation_of_slow_blocks Xs Gs hGs hs)
  letI : StandardBorelSpace P := by
    let D := KacBlockPairPath kacPowerBlockLength
    letI hBlock : ∀ k : ℕ, StandardBorelSpace
        ((Fin (kacPowerBlockLength k) → ℝ) × (Fin (kacPowerBlockLength k) → ℝ)) := by
      intro k
      letI : StandardBorelSpace (Fin (kacPowerBlockLength k) → ℝ) :=
        StandardBorelSpace.pi_countable
      exact StandardBorelSpace.prod
    letI : StandardBorelSpace D := StandardBorelSpace.pi_countable
    letI : StandardBorelSpace (D × D) := StandardBorelSpace.prod
    letI : StandardBorelSpace (ℕ → ℝ) := StandardBorelSpace.pi_countable
    change StandardBorelSpace ((D × D) × (ℕ → ℝ))
    exact StandardBorelSpace.prod
  obtain ⟨m,hm,hfirst,hsecond,hmatch⟩ := exists_sample_with_statistic μs μp
    hXs.measurable hXp.measurable (hXs.map_eq.trans hXp.map_eq.symm)
  letI : IsProbabilityMeasure m := hm
  have hS : MeasurePreserving (Prod.fst : S × P → S) m μs := ⟨measurable_fst,hfirst⟩
  have hP : MeasurePreserving (Prod.snd : S × P → P) m μp := ⟨measurable_snd,hsecond⟩
  let X : S × P → ℕ → ℝ := Xs ∘ Prod.fst
  let G : S × P → ℤ → ℝ := Gs ∘ Prod.fst
  have hX : MeasurePreserving X m (iidCoefficientMeasure ν) := hXs.comp hS
  have hG : MeasurePreserving G m gaussianBilateralMeasure := hGs.comp hS
  have hIandE : ∀ᵐ ω ∂m,
      Tendsto (normalizedRootCount (X ω) (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)) ∧
      Tendsto (fun n : ℕ => (kacEndpointRootCount n (reverseKacCoefficients n (X ω)):ℝ)/
        Real.log (n:ℝ)) atTop (𝓝 0) := by
    filter_upwards [hmatch,hP.quasiMeasurePreserving.ae hIE] with ω hXeq hI
    change Xs ω.1 = Xp ω.2 at hXeq
    simpa only [X,Function.comp_apply,hXeq] using hI
  have ho := hX.quasiMeasurePreserving.ae
    (ae_kacReciprocalOriginCount_div_log_tendsto_zero hExp hmean hsq (β:=15/16) (by norm_num) (by norm_num))
  exact ⟨m,hm,X,G,hX,hG,hIandE.mono (fun _ h => h.1),hIandE.mono (fun _ h => h.2),ho,
    hS.quasiMeasurePreserving.ae hMain⟩

/-- The exterior and whole-line limsup equalities for distinct real roots
of Kac polynomials built from a single centered, unit-variance i.i.d.
sequence with a finite absolute exponential moment. -/
theorem iidKac_limsup_eq_of_finite_absolute_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      limsup (normalizedRootCount ξ {x | 1 < |x|}) atTop=kacCriticalLevel ∧
      limsup (normalizedRootCount ξ univ) atTop=1/Real.pi+kacCriticalLevel := by
  obtain ⟨m,hm,X,G,hX,hG,hI,hE,hO,hMain⟩ :=
    exists_kac_exterior_window_coupling_of_exponential_moment hExp hmean hsq
  letI : IsProbabilityMeasure m := hm
  exact iidKac_limsup_eq_of_window_counts X G hX hG hE
    (kacMainWindowStart (15/16)) (eventually_kacMainWindowStart_lt_coreEndpoint (by norm_num))
    (tendsto_kacMainWindowStart_div_log (by norm_num)) hO hMain hI

end KacLimitSet2611
