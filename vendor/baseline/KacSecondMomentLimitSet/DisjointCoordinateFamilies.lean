import KacSecondMomentLimitSet.FiniteCoordinateEvents
import KacLimitSet2611.BlockIndependence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem disjoint_finite_coordinate_families_independent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} (S : ι → Finset ℕ) (hS : Pairwise (fun i j => Disjoint (S i) (S j))) :
    iIndepFun (fun i => finiteSetVector (S i)) (iidCoefficientMeasure ν) := by
  classical
  let f (p : (i : ι) × S i) : ℕ := p.2.val
  have hInj : Function.Injective f := by
    intro p q hpq
    have hIndex : p.1 = q.1 := by
      by_contra hNe
      have hDisj := Finset.disjoint_left.mp (hS hNe)
      have hQ : p.2.val ∈ S q.1 := by rw [show p.2.val = q.2.val from hpq]; exact q.2.property
      exact hDisj p.2.property hQ
    cases p with
    | mk i x =>
      cases q with
      | mk j y =>
        dsimp only at hIndex
        subst j
        congr
        exact Subtype.ext hpq
  have hFlat := (iidCoefficient_independent ν).precomp hInj
  exact iIndepFun_curry_family (fun i (j : S i) => measurable_pi_apply j.val) hFlat

theorem disjoint_finite_coordinate_family_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} (S : ι → Finset ℕ) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (I : Finset ι) (A : ∀ i, Set (S i → ℝ)) (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    (iidCoefficientMeasure ν).real (⋂ i ∈ I, finiteSetVector (S i) ⁻¹' A i) =
      ∏ i ∈ I, (finiteSetVectorMeasure ν (S i)).real (A i) := by
  have h := congrArg ENNReal.toReal ((disjoint_finite_coordinate_families_independent (ν := ν) S hS).measure_inter_preimage_eq_mul I hA)
  rw [ENNReal.toReal_prod] at h
  change (iidCoefficientMeasure ν).real (⋂ i ∈ I, finiteSetVector (S i) ⁻¹' A i) =
    ∏ i ∈ I, (iidCoefficientMeasure ν).real (finiteSetVector (S i) ⁻¹' A i) at h
  have hMarginal (i : ι) (hi : i ∈ I) :
      (iidCoefficientMeasure ν).real (finiteSetVector (S i) ⁻¹' A i) =
        (finiteSetVectorMeasure ν (S i)).real (A i) :=
    (map_measureReal_apply (continuous_finiteSetVector (S i)).measurable (hA i hi)).symm
  exact h.trans (Finset.prod_congr rfl hMarginal)

end KacSecondMomentLimitSet
