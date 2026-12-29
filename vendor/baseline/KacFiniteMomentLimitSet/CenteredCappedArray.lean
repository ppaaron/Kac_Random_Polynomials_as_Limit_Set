import KacFiniteMomentLimitSet.UniformCappedCoefficientLaws
import KacFiniteMomentLimitSet.TranslatedNonconcentration

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def cappedArrayMeasure (ν : Measure ℝ) (L : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun i => smallCoefficientLaw ν (outlierThreshold L i))

noncomputable def centeredCappedCoordinate (ν : Measure ℝ) (L : ℝ) (i : ℕ) (x : ℕ → ℝ) : ℝ :=
  x i - truncationMean ν (outlierThreshold L i)

set_option maxHeartbeats 1600000 in
theorem exists_centered_capped_array
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ L r ρ : ℝ, 1 ≤ L ∧ 0 < r ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ i, ν (truncationSet (outlierThreshold L i)) ≠ 0) ∧
      IsProbabilityMeasure (cappedArrayMeasure ν L) ∧
      (∀ i, Measurable (centeredCappedCoordinate ν L i)) ∧
      iIndepFun (centeredCappedCoordinate ν L) (cappedArrayMeasure ν L) ∧
      (∀ i, ∀ᵐ x ∂cappedArrayMeasure ν L,
        |centeredCappedCoordinate ν L i x| ≤ (2 * L) * Real.sqrt ((i : ℝ) + 1)) ∧
      (∀ i, (∫ x, centeredCappedCoordinate ν L i x ∂cappedArrayMeasure ν L) = 0) ∧
      (∀ i, (∫ x, centeredCappedCoordinate ν L i x ^ 2 ∂cappedArrayMeasure ν L) ≤ 2) ∧
      (∀ i z, ((cappedArrayMeasure ν L).map (centeredCappedCoordinate ν L i)).real
        (Icc (z - r) (z + r)) ≤ 1 - ρ) ∧
      ∀ N : ℕ, (∑ i ∈ Finset.range N, truncationMean ν (outlierThreshold L i) ^ 2) ≤ 4 / L ^ 2 := by
  obtain ⟨L, r, ρ, hL, hr, hρ, hρOne, hData, hBudget⟩ := uniform_capped_coefficient_laws hp hM hMean hSecond
  have hAt (i : ℕ) := hData (outlierThreshold L i) (outlierThreshold_minimum (by linarith only [hL]) i)
  choose hMass hProbability hId hSquare hMu hRaw hVar hMuSq hBound hCenter hGap using hAt
  letI : ∀ i, IsProbabilityMeasure (smallCoefficientLaw ν (outlierThreshold L i)) := hProbability
  have hP : IsProbabilityMeasure (cappedArrayMeasure ν L) := by unfold cappedArrayMeasure; infer_instance
  letI := hP
  have hEval (i : ℕ) : MeasurePreserving (fun x : ℕ → ℝ => x i)
      (cappedArrayMeasure ν L) (smallCoefficientLaw ν (outlierThreshold L i)) :=
    measurePreserving_eval_infinitePi _ i
  have hLaw (i : ℕ) : HasLaw (fun x : ℕ → ℝ => x i)
      (smallCoefficientLaw ν (outlierThreshold L i)) (cappedArrayMeasure ν L) :=
    ⟨(hEval i).aemeasurable, (hEval i).map_eq⟩
  refine ⟨L, r, ρ, hL, hr, hρ, hρOne, fun i => truncation_mass_ne_zero (hMass i), hP, ?_, ?_, ?_, ?_, ?_, ?_, hBudget⟩
  · intro i
    exact (measurable_pi_apply i).sub_const _
  · exact iIndepFun_infinitePi (P := fun i => smallCoefficientLaw ν (outlierThreshold L i))
      (X := fun i x => x - truncationMean ν (outlierThreshold L i)) (fun i => measurable_id.sub_const _)
  · intro i
    filter_upwards [(hEval i).quasiMeasurePreserving.ae (hBound i)] with x hx
    simpa only [centeredCappedCoordinate, outlierThreshold_eq_sqrt, mul_assoc] using hx
  · intro i
    have h := (hLaw i).integral_comp (measurable_id.sub_const (truncationMean ν (outlierThreshold L i))).aestronglyMeasurable
    exact h.trans (hCenter i)
  · intro i
    have h := (hLaw i).integral_comp
      (((measurable_id.sub_const (truncationMean ν (outlierThreshold L i))).pow_const 2).aestronglyMeasurable)
    exact h.trans_le (hVar i)
  · intro i
    apply interval_nonconcentration_subtract (measurable_pi_apply i)
    intro z
    rw [(hEval i).map_eq]
    exact hGap i z

end KacFiniteMomentLimitSet
