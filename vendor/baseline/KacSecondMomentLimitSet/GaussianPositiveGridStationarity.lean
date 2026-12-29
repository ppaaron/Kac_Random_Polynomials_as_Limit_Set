import KacSecondMomentLimitSet.GaussianPositiveGridAssociation
import KacLimitSet2611.GaussianStationaryCounts

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

def pathPositiveGrid (S : Finset ℝ) : Set (ℝ → ℝ) :=
  {f | ∀ t : S, 0 < f t.val}

theorem measurableSet_pathPositiveGrid (S : Finset ℝ) : MeasurableSet (pathPositiveGrid S) := by
  have hEq : pathPositiveGrid S = ⋂ t : S, {f | 0 < f t.val} := by
    ext f
    simp [pathPositiveGrid]
  rw [hEq]
  exact MeasurableSet.iInter (fun t => measurableSet_lt measurable_const (measurable_pi_apply t.val))

theorem gaussian_positive_grid_translate_probability (S : Finset ℝ) (c : ℝ) :
    gaussianCoefficientMeasure.real (gaussianPositiveGrid (S.image (fun t => t + c))) =
      gaussianCoefficientMeasure.real (gaussianPositiveGrid S) := by
  classical
  let P (g : ℕ → ℝ) (t : ℝ) := gaussianRegularProcess t g
  let Q (g : ℕ → ℝ) (t : ℝ) := gaussianRegularProcess (t + c) g
  have hP : Measurable P := measurable_pi_lambda _ measurable_gaussianRegularProcess
  have hQ : Measurable Q := measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess (t+c))
  have hPreP : P ⁻¹' pathPositiveGrid S = gaussianPositiveGrid S := rfl
  have hPreQ : Q ⁻¹' pathPositiveGrid S = gaussianPositiveGrid (S.image (fun t => t+c)) := by
    ext g
    simp only [Set.mem_preimage, pathPositiveGrid, gaussianPositiveGrid, Set.mem_setOf_eq, Subtype.forall,
      Finset.mem_image, forall_exists_index, and_imp]
    constructor
    · intro h t s hs he
      subst t
      exact h s hs
    · intro h s hs
      exact h (s+c) s hs rfl
  have hLaw : gaussianCoefficientMeasure.map Q = gaussianCoefficientMeasure.map P := gaussianRegularProcess_map_translate c
  have hProb := congrArg (fun μ : Measure (ℝ → ℝ) => μ.real (pathPositiveGrid S)) hLaw
  change (gaussianCoefficientMeasure.map Q).real (pathPositiveGrid S) =
    (gaussianCoefficientMeasure.map P).real (pathPositiveGrid S) at hProb
  rw [map_measureReal_apply hQ (measurableSet_pathPositiveGrid S),
    map_measureReal_apply hP (measurableSet_pathPositiveGrid S), hPreQ, hPreP] at hProb
  exact hProb

theorem gaussian_positive_grid_association_any (S T : Finset ℝ) :
    gaussianCoefficientMeasure.real (gaussianPositiveGrid S) * gaussianCoefficientMeasure.real (gaussianPositiveGrid T) ≤
      gaussianCoefficientMeasure.real (gaussianPositiveGrid (S ∪ T)) := by
  classical
  let c : ℝ := ∑ t ∈ S ∪ T, |t|
  have hShift (t : ℝ) (ht : t ∈ S ∪ T) : 0 ≤ t+c := by
    have hAbs : |t| ≤ c := Finset.single_le_sum (fun u _ => abs_nonneg u) ht
    have hLower := neg_abs_le t
    linarith
  have hS : ∀ t ∈ S.image (fun t => t+c), 0 ≤ t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact hShift u (Finset.mem_union_left T hu)
  have hT : ∀ t ∈ T.image (fun t => t+c), 0 ≤ t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact hShift u (Finset.mem_union_right S hu)
  have h := gaussian_positive_grid_association (S.image (fun t => t+c)) (T.image (fun t => t+c)) hS hT
  rw [gaussian_positive_grid_translate_probability, gaussian_positive_grid_translate_probability,
    ← Finset.image_union, gaussian_positive_grid_translate_probability] at h
  exact h

end KacSecondMomentLimitSet
