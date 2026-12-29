import KacFiniteMomentLimitSet.StandardizedTruncation
import KacLimitSet2611.FiniteBlockLocalMGFCoupling

set_option autoImplicit false

/-! Undo the conditional centering and variance normalization in the full
finite vector coupling. Both vector marginals and the exponential error
identity are preserved exactly. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem restore_standardized_truncation_law {ν : Measure ℝ} {B : ℝ}
    (hV : 0 < truncationVariance ν B) :
    (standardizedTruncationLaw ν B).map
      (fun x : ℝ => Real.sqrt (truncationVariance ν B) * x + truncationMean ν B) = smallCoefficientLaw ν B := by
  have hs : Real.sqrt (truncationVariance ν B) ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  rw [standardizedTruncationLaw, Measure.map_map (by fun_prop) (truncationStandardize_measurable ν B)]
  have hEq : (fun x : ℝ => Real.sqrt (truncationVariance ν B) * x + truncationMean ν B) ∘
      truncationStandardize ν B = id := by
    funext x
    dsimp [truncationStandardize]
    field_simp [hs]
    <;> ring
  rw [hEq, Measure.map_id]

noncomputable def conditionalBlockError {d : ℕ} (ν : Measure ℝ) (B : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ i, (z.1 i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * z.2 i)

theorem conditionalBlockError_measurable (d : ℕ) (ν : Measure ℝ) (B : ℝ) :
    Measurable (@conditionalBlockError d ν B) :=
  Finset.measurable_sum _ (fun i _ => (((measurable_pi_apply i).comp measurable_fst).sub_const _).sub
    (((measurable_pi_apply i).comp measurable_snd).const_mul _))

noncomputable def restoreTruncatedPair {d : ℕ} (ν : Measure ℝ) (B : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  ((fun i => Real.sqrt (truncationVariance ν B) * z.1 i + truncationMean ν B), z.2)

theorem restoreTruncatedPair_measurable (d : ℕ) (ν : Measure ℝ) (B : ℝ) :
    Measurable (@restoreTruncatedPair d ν B) :=
  (measurable_pi_lambda _ (fun i => (((measurable_pi_apply i).comp measurable_fst).const_mul _).add_const _)).prodMk
    measurable_snd

theorem conditionalBlockError_restored {d : ℕ} (ν : Measure ℝ) (B : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    conditionalBlockError ν B (restoreTruncatedPair ν B z) =
      Real.sqrt (truncationVariance ν B) * finiteBlockTotalError z := by
  unfold conditionalBlockError restoreTruncatedPair finiteBlockTotalError
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem restore_truncated_finite_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ} {d : ℕ}
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hV : 0 < truncationVariance ν B)
    (P : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure P]
    (hFirst : P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => standardizedTruncationLaw ν B))
    (hSecond : P.map Prod.snd = standardGaussianFinProduct d) :
    ∃ Q : Measure ((Fin d → ℝ) × (Fin d → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = Measure.infinitePi (fun _ : Fin d => smallCoefficientLaw ν B) ∧
      Q.map Prod.snd = standardGaussianFinProduct d ∧
      ∀ t : ℝ,
        (Integrable (fun z => Real.exp (t * conditionalBlockError ν B z)) Q ↔
          Integrable (fun z => Real.exp ((Real.sqrt (truncationVariance ν B) * t) * finiteBlockTotalError z)) P) ∧
        mgf (conditionalBlockError ν B) Q t = mgf finiteBlockTotalError P (Real.sqrt (truncationVariance ν B) * t) := by
  letI := standardizedTruncationLaw_probability hMass
  let F := @restoreTruncatedPair d ν B
  let Q := P.map F
  have hF : Measurable F := restoreTruncatedPair_measurable d ν B
  have hRestore : Measurable (fun z : Fin d → ℝ => fun i =>
      Real.sqrt (truncationVariance ν B) * z i + truncationMean ν B) := by fun_prop
  refine ⟨Q, Measure.isProbabilityMeasure_map hF.aemeasurable, ?_, ?_, ?_⟩
  · change (P.map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    change P.map ((fun z : Fin d → ℝ => fun i => Real.sqrt (truncationVariance ν B) * z i + truncationMean ν B) ∘ Prod.fst) = _
    rw [← Measure.map_map hRestore measurable_fst, hFirst,
      Measure.infinitePi_map_pi (f := fun _ : Fin d => fun x : ℝ =>
        Real.sqrt (truncationVariance ν B) * x + truncationMean ν B) _ (fun _ => by fun_prop)]
    simp_rw [restore_standardized_truncation_law hV]
  · change (P.map F).map Prod.snd = _
    rw [Measure.map_map measurable_snd hF]
    exact hSecond
  · intro t
    have hProbe : Measurable (fun z => Real.exp (t * conditionalBlockError (d := d) ν B z)) :=
      ((conditionalBlockError_measurable d ν B).const_mul t).exp
    have hEq : (fun z => Real.exp (t * conditionalBlockError (d := d) ν B z)) ∘ F =
        fun z => Real.exp ((Real.sqrt (truncationVariance ν B) * t) * finiteBlockTotalError z) := by
      funext z
      rw [Function.comp_apply, conditionalBlockError_restored]
      congr 1
      ring
    constructor
    · change Integrable _ (P.map F) ↔ _
      rw [integrable_map_measure hProbe.aestronglyMeasurable hF.aemeasurable, hEq]
    · change (∫ z, Real.exp (t * conditionalBlockError ν B z) ∂P.map F) = _
      rw [integral_map hF.aemeasurable hProbe.aestronglyMeasurable]
      change (∫ z, ((fun q => Real.exp (t * conditionalBlockError ν B q)) ∘ F) z ∂P) = _
      rw [hEq]
      rfl

end KacFiniteMomentLimitSet
