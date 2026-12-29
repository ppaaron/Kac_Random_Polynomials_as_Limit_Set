import KacLimitSet2611.ExponentialCoefficientLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611

namespace KacSecondMomentLimitSet

def finiteSetVector (J : Finset ℕ) (ξ : ℕ → ℝ) : J → ℝ := fun j => ξ j.val

theorem continuous_finiteSetVector (J : Finset ℕ) : Continuous (finiteSetVector J) :=
  continuous_pi (fun j => continuous_apply j.val)

noncomputable def finiteSetVectorMeasure (ν : Measure ℝ) (J : Finset ℕ) : Measure (J → ℝ) :=
  (iidCoefficientMeasure ν).map (finiteSetVector J)

theorem disjoint_finite_coordinate_event_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S T : Finset ℕ} (hST : Disjoint S T) {A : Set (S → ℝ)} {B : Set (T → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (iidCoefficientMeasure ν).real ((finiteSetVector S ⁻¹' A) ∩ (finiteSetVector T ⁻¹' B)) =
      (finiteSetVectorMeasure ν S).real A*(finiteSetVectorMeasure ν T).real B := by
  have hInd := (iidCoefficient_independent ν).indepFun_finset S T hST (fun i => measurable_pi_apply i)
  have h := congrArg ENNReal.toReal (hInd.measure_inter_preimage_eq_mul A B hA hB)
  simp only [ENNReal.toReal_mul] at h
  change (iidCoefficientMeasure ν).real ((finiteSetVector S ⁻¹' A) ∩ (finiteSetVector T ⁻¹' B)) =
    (iidCoefficientMeasure ν).real (finiteSetVector S ⁻¹' A)*(iidCoefficientMeasure ν).real (finiteSetVector T ⁻¹' B) at h
  rw [finiteSetVectorMeasure,finiteSetVectorMeasure,map_measureReal_apply (continuous_finiteSetVector S).measurable hA,
    map_measureReal_apply (continuous_finiteSetVector T).measurable hB]
  exact h

theorem disjoint_finite_coordinate_good_probability_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S T : Finset ℕ} (hST : Disjoint S T) {A : Set (S → ℝ)} {B : Set (T → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {p q : ℝ} (hp : 0 ≤ p)
    (hPA : p ≤ (finiteSetVectorMeasure ν S).real A) (hPB : q ≤ (finiteSetVectorMeasure ν T).real B) :
    p*q ≤ (iidCoefficientMeasure ν).real ((finiteSetVector S ⁻¹' A) ∩ (finiteSetVector T ⁻¹' B)) := by
  rw [disjoint_finite_coordinate_event_probability hST hA hB]
  exact (mul_le_mul_of_nonneg_left hPB hp).trans (mul_le_mul_of_nonneg_right hPA measureReal_nonneg)

end KacSecondMomentLimitSet
