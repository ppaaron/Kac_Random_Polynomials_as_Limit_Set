import KacFiniteMomentLimitSet.SharedSignedComplexTail
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

/-! Construct the two-sign shared coupling by interleaving two ordinary
couplings before a fresh independent filling of the original coefficients. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

@[reducible]
def ParityCouplingSpace (Ω : Type*) := (ℕ → ℝ) × ((Ω × Ω) × (ℕ → ℝ))

set_option maxHeartbeats 1200000 in
theorem signed_shared_coupling_of_ordinary_local {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B A s : ℝ} {d : ℕ}
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (P : Measure Ω) [IsProbabilityMeasure P] (Y g : Ω → ℕ → ℝ)
    (hY : MeasurePreserving Y P (iidCoefficientMeasure (smallCoefficientLaw ν B)))
    (hg : MeasurePreserving g P gaussianCoefficientMeasure)
    (hTail : ∀ (N : ℕ) (u : ℝ), 0 < u →
      P.real {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r <
        |∑ i ∈ Finset.Ico l r, (Y ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * g ω i)|} ≤
          6 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u)) :
    ∃ R : Measure (ParityCouplingSpace Ω), IsProbabilityMeasure R ∧
      ∃ X η : ParityCouplingSpace Ω → ℕ → ℝ,
      ∃ G : ParityCouplingSpace Ω → ℤ → ℝ,
        MeasurePreserving X R (iidCoefficientMeasure ν) ∧
        MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)) ∧
        MeasurePreserving G R gaussianBilateralMeasure ∧
        IndepFun (fun ω => fun i => revealedCoefficient B (X ω i)) G R ∧
        MeasurePreserving (fun ω => fun i => (X ω i, η ω i)) R
          (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)) ∧
        ∀ (N : ℕ) (u a : ℝ), 0 < u →
          R.real {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n, n + 1 ≤ N ∧ ∃ z : ℂ,
            0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧ 2 * complexCouplingErrorBound A s B u d a <
              ‖(Complex.cosh z)⁻¹ * ∑ j ∈ Finset.range (n + 1),
                (((σ ^ j * (η ω (n - j) - truncationMean ν B - Real.sqrt (truncationVariance ν B) *
                  gaussianForwardCoefficients (G ω) (n - j)) : ℝ)) : ℂ) * Complex.tanh z ^ j‖} ≤
              12 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
  letI := smallCoefficientLaw_probability hMass
  let Q := (P.prod P).prod gaussianCoefficientMeasure
  let Y₀ (p : Ω × Ω) := interleaveKacCoefficients (Y p.1) (Y p.2)
  let g₀ (p : Ω × Ω) := interleaveKacCoefficients (g p.1) (g p.2)
  have hY₀ : MeasurePreserving Y₀ (P.prod P) (iidCoefficientMeasure (smallCoefficientLaw ν B)) :=
    (measurePreserving_interleaveKacCoefficients (smallCoefficientLaw ν B)).comp (hY.prod hY)
  have hInterleave : MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ → ℝ) => interleaveKacCoefficients p.1 p.2)
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) gaussianCoefficientMeasure := by
    simpa only [iidCoefficientMeasure_gaussian] using measurePreserving_interleaveKacCoefficients (gaussianReal 0 1)
  have hg₀ : MeasurePreserving g₀ (P.prod P) gaussianCoefficientMeasure := hInterleave.comp (hg.prod hg)
  let e := iidCoefficientSplitEquiv Equiv.intEquivNatSumNat.symm
  let H (p : (Ω × Ω) × (ℕ → ℝ)) := e.symm (g₀ p.1, p.2)
  let Z (p : (Ω × Ω) × (ℕ → ℝ)) := Y₀ p.1
  have hSplit : MeasurePreserving e gaussianBilateralMeasure (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) :=
    measurePreserving_iidCoefficientSplit Equiv.intEquivNatSumNat.symm (gaussianReal 0 1)
  have hH : MeasurePreserving H Q gaussianBilateralMeasure := (MeasurePreserving.symm e hSplit).comp
    (hg₀.prod (MeasurePreserving.id gaussianCoefficientMeasure))
  have hZ : MeasurePreserving Z Q (iidCoefficientMeasure (smallCoefficientLaw ν B)) := hY₀.comp measurePreserving_fst
  let R := (iidCoefficientMeasure ν).prod Q
  let X (ω : ParityCouplingSpace Ω) := reconstructArray (truncationSet B) (ω.1, Z ω.2)
  let η (ω : ParityCouplingSpace Ω) := Z ω.2
  let G (ω : ParityCouplingSpace Ω) := H ω.2
  have hFill := independent_array_revealed_coupling hMass Z hZ H hH.measurable
  have hEta : MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)) := hZ.comp measurePreserving_snd
  have hGauss : MeasurePreserving G R gaussianBilateralMeasure := hH.comp measurePreserving_snd
  have hRaw : MeasurePreserving (fun ω : ParityCouplingSpace Ω => ω.1) R (iidCoefficientMeasure ν) := measurePreserving_fst
  have hRawEta : IndepFun (fun ω : ParityCouplingSpace Ω => ω.1) η R := indepFun_prod measurable_id hZ.measurable
  have hPair := filled_pair_array_product_law hMass (fun ω : ParityCouplingSpace Ω => ω.1) X η hRaw hEta hRawEta
    (fun _ _ => rfl)
  have hForward (ω : ParityCouplingSpace Ω) : gaussianForwardCoefficients (G ω) = g₀ ω.2.1 := by
    funext j
    exact congrArg (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 j) (e.apply_symm_apply (g₀ ω.2.1, ω.2.2))
  have hParents : MeasurePreserving (fun ω : ParityCouplingSpace Ω => ω.2.1) R (P.prod P) :=
    (show MeasurePreserving Prod.fst Q (P.prod P) from measurePreserving_fst).comp measurePreserving_snd
  have hEven : MeasurePreserving (fun ω : ParityCouplingSpace Ω => ω.2.1.1) R P := measurePreserving_fst.comp hParents
  have hOdd : MeasurePreserving (fun ω : ParityCouplingSpace Ω => ω.2.1.2) R P := measurePreserving_snd.comp hParents
  refine ⟨R, inferInstance, X, η, G, hFill.1, hEta, hGauss, hFill.2.1, hPair.1, ?_⟩
  intro N u a hu
  let E : Set Ω := {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r <
    |∑ i ∈ Finset.Ico l r, (Y ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * g ω i)|}
  let f (ω : ParityCouplingSpace Ω) (i : ℕ) := Y ω.2.1.1 i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * g ω.2.1.1 i
  let h (ω : ParityCouplingSpace Ω) (i : ℕ) := Y ω.2.1.2 i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * g ω.2.1.2 i
  have hF : R.real {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r <
      |∑ i ∈ Finset.Ico l r, f ω i|} ≤ 6 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
    exact (measureReal_preimage_le_of_preserving hEven E).trans (hTail N u hu)
  have hG : R.real {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r <
      |∑ i ∈ Finset.Ico l r, h ω i|} ≤ 6 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
    exact (measureReal_preimage_le_of_preserving hOdd E).trans (hTail N u hu)
  have hAll := signed_complex_tail_of_two_interval_tails (a := a) f h hA hB hu.le hF hG
  have hIdentity (ω : ParityCouplingSpace Ω) : interleaveKacCoefficients (f ω) (h ω) = fun i =>
      η ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * gaussianForwardCoefficients (G ω) i := by
    rw [interleave_affine_error, hForward]
  simpa only [hIdentity, show (6 : ℝ) * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) +
    6 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) = 12 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) by ring] using hAll

end KacFiniteMomentLimitSet
