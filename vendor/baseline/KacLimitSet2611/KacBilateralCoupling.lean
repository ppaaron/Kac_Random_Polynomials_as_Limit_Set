import KacLimitSet2611.IidCoefficientSplit
import KacLimitSet2611.KacOrdinaryPrefixCoupling
import KacLimitSet2611.GaussianDegreeProcess
import KacLimitSet2611.GaussianForwardCoordinates

/-! Transfer an ordinary one-sided approximation to the signed and
bilateral coupling used for the Kac polynomial theorem. -/
open Filter MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem measurePreserving_interleaveKacCoefficients (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ → ℝ) => interleaveKacCoefficients p.1 p.2)
      ((iidCoefficientMeasure ν).prod (iidCoefficientMeasure ν)) (iidCoefficientMeasure ν) := by
  let e := iidCoefficientSplitEquiv Equiv.natSumNatEquivNat
  have h := MeasurePreserving.symm e (measurePreserving_iidCoefficientSplit Equiv.natSumNatEquivNat ν)
  convert h using 1
  funext p j
  change Sum.elim p.1 p.2 (Equiv.natSumNatEquivNat.symm j)=_
  rw [show e.symm = (MeasurableEquiv.sumPiEquivProdPi (fun _ : ℕ ⊕ ℕ => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) Equiv.natSumNatEquivNat) from rfl,
    MeasurableEquiv.trans_apply]
  obtain ⟨k,rfl⟩ := Equiv.natSumNatEquivNat.surjective j
  rw [Equiv.symm_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases k <;> rfl

theorem exists_bilateralKacGaussianCoupling_of_ordinary
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ξ g : Ω → ℕ → ℝ)
    (hξ : MeasurePreserving ξ μ (iidCoefficientMeasure ν))
    (hg : MeasurePreserving g μ gaussianCoefficientMeasure)
    (hlog : ∀ᵐ ω ∂μ, LogarithmicKacOrdinaryPrefixApproximation (ξ ω) (g ω)) :
    ∃ (X : (Ω × Ω) × (ℕ → ℝ) → ℕ → ℝ) (G : (Ω × Ω) × (ℕ → ℝ) → ℤ → ℝ),
      MeasurePreserving X ((μ.prod μ).prod gaussianCoefficientMeasure) (iidCoefficientMeasure ν) ∧
      MeasurePreserving G ((μ.prod μ).prod gaussianCoefficientMeasure) gaussianBilateralMeasure ∧
      ∀ᵐ ω ∂((μ.prod μ).prod gaussianCoefficientMeasure),
        LogarithmicKacPrefixApproximation (X ω) (gaussianForwardCoefficients (G ω)) := by
  let P := μ.prod μ
  let Q := P.prod gaussianCoefficientMeasure
  let e := iidCoefficientSplitEquiv Equiv.intEquivNatSumNat.symm
  let Xi (p : Ω × Ω) := interleaveKacCoefficients (ξ p.1) (ξ p.2)
  let Gi (p : Ω × Ω) := interleaveKacCoefficients (g p.1) (g p.2)
  let X (p : (Ω × Ω) × (ℕ → ℝ)) := Xi p.1
  let G (p : (Ω × Ω) × (ℕ → ℝ)) := e.symm (Gi p.1,p.2)
  have hXi : MeasurePreserving Xi P (iidCoefficientMeasure ν) :=
    (measurePreserving_interleaveKacCoefficients ν).comp (hξ.prod hξ)
  have hIG : MeasurePreserving
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) => interleaveKacCoefficients p.1 p.2)
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) gaussianCoefficientMeasure := by
    simpa only [iidCoefficientMeasure_gaussian] using
      measurePreserving_interleaveKacCoefficients (gaussianReal 0 1)
  have hGi : MeasurePreserving Gi P gaussianCoefficientMeasure := hIG.comp (hg.prod hg)
  have hS : MeasurePreserving e gaussianBilateralMeasure
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) := by
    simpa only [iidCoefficientMeasure_gaussian] using
      measurePreserving_iidCoefficientSplit Equiv.intEquivNatSumNat.symm (gaussianReal 0 1)
  have hf (p : (Ω × Ω) × (ℕ → ℝ)) : gaussianForwardCoefficients (G p)=Gi p.1 := by
    funext j
    exact congrArg (fun x : (ℕ → ℝ) × (ℕ → ℝ) => x.1 j) (e.apply_symm_apply (Gi p.1,p.2))
  refine ⟨X,G,hXi.comp measurePreserving_fst, (MeasurePreserving.symm e hS).comp
    (hGi.prod (MeasurePreserving.id gaussianCoefficientMeasure)),?_⟩
  have h₀ : ∀ᵐ p ∂P, LogarithmicKacOrdinaryPrefixApproximation (ξ p.1) (g p.1) :=
    measurePreserving_fst.quasiMeasurePreserving.ae hlog
  have h₁ : ∀ᵐ p ∂P, LogarithmicKacOrdinaryPrefixApproximation (ξ p.2) (g p.2) :=
    measurePreserving_snd.quasiMeasurePreserving.ae hlog
  have h : ∀ᵐ p ∂P, LogarithmicKacPrefixApproximation (Xi p) (Gi p) := by
    filter_upwards [h₀,h₁] with p hp hq
    exact hp.interleave hq
  have h' : ∀ᵐ p ∂Q, LogarithmicKacPrefixApproximation (Xi p.1) (Gi p.1) :=
    measurePreserving_fst.quasiMeasurePreserving.ae h
  filter_upwards [h'] with p hp
  rw [hf p]
  exact hp

end KacLimitSet2611
