import KacFiniteMomentLimitSet.RevealedSparseData
import KacLimitSet2611.GrowingBlockProductLaw
import KacLimitSet2611.KacBilateralCoupling

set_option autoImplicit false

/-! A single bilateral Gaussian array, shared by all reversed rows, is
constructed from independent finite vector couplings. It is independent
of the complete revealed coefficient data after independent filling.
The analytic approximation estimates are separate proof obligations. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

@[reducible]
def CouplingBlockSpace (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

@[reducible]
def SharedGaussianArraySpace (d : ℕ) := (ℕ → ℝ) × ((ℕ → CouplingBlockSpace d) × (ℕ → ℝ))

theorem shared_gaussian_array_of_finite_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ} {d : ℕ} (hd : 0 < d)
    (hMass : ν (truncationSet B) ≠ 0)
    (P : Measure (CouplingBlockSpace d)) [IsProbabilityMeasure P]
    (hFirst : P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => smallCoefficientLaw ν B))
    (hSecond : P.map Prod.snd = standardGaussianFinProduct d) :
    ∃ R : Measure (SharedGaussianArraySpace d), IsProbabilityMeasure R ∧
      ∃ X η : SharedGaussianArraySpace d → ℕ → ℝ,
      ∃ G : SharedGaussianArraySpace d → ℤ → ℝ,
        MeasurePreserving X R (iidCoefficientMeasure ν) ∧
        MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)) ∧
        MeasurePreserving G R gaussianBilateralMeasure ∧
        IndepFun (fun ω => fun i => revealedCoefficient B (X ω i)) G R ∧
        MeasurePreserving (fun ω : SharedGaussianArraySpace d => ω.1) R (iidCoefficientMeasure ν) ∧
        IndepFun (fun ω : SharedGaussianArraySpace d => ω.1) η R ∧
        iIndepFun (fun k : ℕ => fun ω : SharedGaussianArraySpace d => ω.2.1 k) R ∧
        (∀ k : ℕ, R.map (fun ω : SharedGaussianArraySpace d => ω.2.1 k) = P) ∧
        (∀ ω, η ω = concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω.2.1 k).1) ∧
          gaussianForwardCoefficients (G ω) = concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω.2.1 k).2) ∧
          ∀ i, X ω i = conditionalReconstruct (truncationSet B) (ω.1 i, η ω i)) := by
  letI := smallCoefficientLaw_probability hMass
  let Ω := ℕ → CouplingBlockSpace d
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => P)
  let η₀ (ω : Ω) := concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω k).1)
  let g₀ (ω : Ω) := concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω k).2)
  have hη₀ : MeasurePreserving η₀ μ (iidCoefficientMeasure (smallCoefficientLaw ν B)) :=
    measurePreserving_concatenateGrowingBlocks (fun _ : ℕ => hd) (fun _ : ℕ => P)
      (fun _ => Prod.fst) (fun _ => ⟨measurable_fst, hFirst⟩)
  have hg₀ : MeasurePreserving g₀ μ gaussianCoefficientMeasure :=
    measurePreserving_concatenateGrowingBlocks (fun _ : ℕ => hd) (fun _ : ℕ => P)
      (fun _ => Prod.snd) (fun _ => ⟨measurable_snd, hSecond⟩)
  let Q := μ.prod gaussianCoefficientMeasure
  let e := iidCoefficientSplitEquiv Equiv.intEquivNatSumNat.symm
  let H (z : Ω × (ℕ → ℝ)) := e.symm (g₀ z.1, z.2)
  let Y (z : Ω × (ℕ → ℝ)) := η₀ z.1
  have hSplit : MeasurePreserving e gaussianBilateralMeasure
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) :=
    measurePreserving_iidCoefficientSplit Equiv.intEquivNatSumNat.symm (gaussianReal 0 1)
  have hH : MeasurePreserving H Q gaussianBilateralMeasure :=
    (MeasurePreserving.symm e hSplit).comp (hg₀.prod (MeasurePreserving.id gaussianCoefficientMeasure))
  have hY : MeasurePreserving Y Q (iidCoefficientMeasure (smallCoefficientLaw ν B)) :=
    hη₀.comp measurePreserving_fst
  have hForward (z : Ω × (ℕ → ℝ)) : gaussianForwardCoefficients (H z) = g₀ z.1 := by
    funext j
    exact congrArg (fun x : (ℕ → ℝ) × (ℕ → ℝ) => x.1 j) (e.apply_symm_apply (g₀ z.1, z.2))
  let R := (iidCoefficientMeasure ν).prod Q
  let X (ω : SharedGaussianArraySpace d) := reconstructArray (truncationSet B) (ω.1, Y ω.2)
  let η (ω : SharedGaussianArraySpace d) := Y ω.2
  let G (ω : SharedGaussianArraySpace d) := H ω.2
  have hFill := independent_array_revealed_coupling hMass Y hY H hH.measurable
  have hParent : MeasurePreserving (fun ω : SharedGaussianArraySpace d => ω.2.1) R μ :=
    (show MeasurePreserving Prod.fst Q μ from measurePreserving_fst).comp measurePreserving_snd
  have hEval (k : ℕ) : MeasurePreserving (fun ω : SharedGaussianArraySpace d => ω.2.1 k) R P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) k).comp hParent
  have hBlocks : iIndepFun (fun k : ℕ => fun ω : SharedGaussianArraySpace d => ω.2.1 k) R := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => (hEval k).measurable)]
    simp_rw [(fun k => (hEval k).map_eq)]
    exact hParent.map_eq
  have hRawEta : IndepFun (fun ω : SharedGaussianArraySpace d => ω.1) η R :=
    indepFun_prod measurable_id hY.measurable
  refine ⟨R, inferInstance, X, η, G, hFill.1, hY.comp measurePreserving_snd,
    hH.comp measurePreserving_snd, hFill.2.1, measurePreserving_fst, hRawEta,
    hBlocks, (fun k => (hEval k).map_eq), ?_⟩
  intro ω
  exact ⟨rfl, hForward ω.2, fun _ => rfl⟩

end KacFiniteMomentLimitSet
