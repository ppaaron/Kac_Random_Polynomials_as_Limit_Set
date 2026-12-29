import KacLimitSet2611.KacFiniteBlockTailGluing
import KacLimitSet2611.KacBilateralCoupling
import KacLimitSet2611.KacForwardInnerLaw

/-! The exact finite strong approximation bound suffices for the infinite
bilateral coupling used in the Kac theorem. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

def KacFiniteStrongApproximation (ν : Measure ℝ) : Prop :=
  ∃ A ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∀ d : ℕ, 0 < d →
      ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)), IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) ∧
        P.map Prod.snd = Measure.infinitePi (fun _ : Fin d => gaussianReal 0 1) ∧
        ∀ x : ℝ, 0 ≤ x →
          P.real (kacFiniteCouplingBad Prod.fst Prod.snd (C*Real.log ((d:ℝ)+1)+x)) ≤ A*Real.exp (-c*x)

theorem exists_ordinaryKacGaussianCoupling_of_finiteStrongApproximation
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : KacFiniteStrongApproximation ν) :
    let Ω := (k : ℕ) → (Fin (kacCouplingBlockLength k) → ℝ) × (Fin (kacCouplingBlockLength k) → ℝ)
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ (ξ G : Ω → ℕ → ℝ),
        MeasurePreserving ξ μ (iidCoefficientMeasure ν) ∧
        MeasurePreserving G μ gaussianCoefficientMeasure ∧
        ∀ᵐ ω ∂μ, LogarithmicKacOrdinaryPrefixApproximation (ξ ω) (G ω) := by
  obtain ⟨A,_,C,hC,c,hc,ht⟩ := h
  choose P hP using (fun k : ℕ => ht (kacCouplingBlockLength k) (kacCouplingBlockLength_pos k))
  letI : ∀ k, IsProbabilityMeasure (P k) := fun k => (hP k).1
  let μ := Measure.infinitePi P
  let X (k : ℕ) : ((Fin (kacCouplingBlockLength k) → ℝ) × (Fin (kacCouplingBlockLength k) → ℝ)) →
      Fin (kacCouplingBlockLength k) → ℝ := Prod.fst
  let Y (k : ℕ) : ((Fin (kacCouplingBlockLength k) → ℝ) × (Fin (kacCouplingBlockLength k) → ℝ)) →
      Fin (kacCouplingBlockLength k) → ℝ := Prod.snd
  refine ⟨μ,inferInstance,_,_,
    measurePreserving_concatenateKacCouplingBlocks P X (fun k => ⟨measurable_fst,(hP k).2.1⟩),
    ?_, ae_logarithmicKacOrdinaryPrefixApproximation_of_finite_block_tails P X Y
      (fun _ => measurable_fst) (fun _ => measurable_snd) hC hc (fun k => (hP k).2.2.2)⟩
  simpa only [iidCoefficientMeasure_gaussian] using
    measurePreserving_concatenateKacCouplingBlocks P Y (fun k => ⟨measurable_snd,(hP k).2.2.1⟩)

theorem iidKac_limsup_eq_of_finiteStrongApproximation_and_origin
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsecond : (∫ x : ℝ, x^2 ∂ν)=1) (hExp : HasAbsoluteExponentialMoment ν)
    (hfinite : KacFiniteStrongApproximation ν)
    {β : ℝ} (hβ₀ : (3:ℝ)/4 < β) (hβ₁ : β < 1)
    (horigin : ∀ᵐ η ∂iidCoefficientMeasure ν, Tendsto (fun n : ℕ =>
      (kacReciprocalOriginCount η n (kacMainWindowStart β n):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0)) :
    ∀ᵐ η ∂iidCoefficientMeasure ν,
      limsup (normalizedRootCount η {x | 1 < |x|}) atTop=kacCriticalLevel ∧
      limsup (normalizedRootCount η univ) atTop=1/Real.pi+kacCriticalLevel := by
  obtain ⟨μ,hμ,X,Y,hX,hY,hlog⟩ := exists_ordinaryKacGaussianCoupling_of_finiteStrongApproximation hfinite
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨ξ,G,hξ,hG,hc⟩ := exists_bilateralKacGaussianCoupling_of_ordinary X Y hX hY hlog
  exact iidKac_limsup_eq_of_logarithmic_coupling_and_origin ξ G hξ hG hsecond hExp hc hβ₀ hβ₁
    (hξ.quasiMeasurePreserving.ae horigin)

end KacLimitSet2611
