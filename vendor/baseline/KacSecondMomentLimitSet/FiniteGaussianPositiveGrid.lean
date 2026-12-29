import KacSecondMomentLimitSet.IncreasingEventAssociation
import KacLimitSet2611.GaussianSechL2
import KacLimitSet2611.GaussianZeroSeriesBridge

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def finiteGaussianSechValue (n : ℕ) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), sechFeature j.val t * x j

theorem measurable_finiteGaussianSechValue (n : ℕ) (t : ℝ) : Measurable (finiteGaussianSechValue n t) := by
  exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))

theorem finiteGaussianSechValue_monotone (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : Monotone (finiteGaussianSechValue n t) := by
  have hTan : 0 ≤ Real.tanh t := by simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone ht
  intro x y hxy
  apply Finset.sum_le_sum
  intro j hj
  have hFeature : 0 ≤ sechFeature j.val t := by unfold sechFeature; positivity
  exact mul_le_mul_of_nonneg_left (hxy j) hFeature

def finiteGaussianPositiveGrid (n : ℕ) (S : Finset ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | ∀ t : S, 0 < finiteGaussianSechValue n t.val x}

theorem measurableSet_finiteGaussianPositiveGrid (n : ℕ) (S : Finset ℝ) :
    MeasurableSet (finiteGaussianPositiveGrid n S) := by
  have hEq : finiteGaussianPositiveGrid n S = ⋂ t : S, {x | 0 < finiteGaussianSechValue n t.val x} := by ext x; simp [finiteGaussianPositiveGrid]
  rw [hEq]
  exact MeasurableSet.iInter (fun t => measurableSet_lt measurable_const (measurable_finiteGaussianSechValue n t.val))

theorem finiteGaussianPositiveGrid_upper (n : ℕ) (S : Finset ℝ) (hS : ∀ t ∈ S, 0 ≤ t) :
    ∀ x ∈ finiteGaussianPositiveGrid n S, ∀ y, x ≤ y → y ∈ finiteGaussianPositiveGrid n S := by
  intro x hx y hxy t
  exact (hx t).trans_le (finiteGaussianSechValue_monotone n (hS t.val t.property) hxy)

theorem gaussian_finite_prefix_preserving (n : ℕ) :
    MeasurePreserving (fun g : ℕ → ℝ => fun j : Fin (n + 1) => g j.val)
      gaussianCoefficientMeasure (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)) := by
  have hMeas (j : Fin (n + 1)) : Measurable (fun g : ℕ → ℝ => g j.val) := measurable_pi_apply j.val
  have hInd : iIndepFun (fun j : Fin (n + 1) => fun g : ℕ → ℝ => g j.val) gaussianCoefficientMeasure :=
    gaussianCoefficient_independent.precomp Fin.val_injective
  have hEach (j : Fin (n + 1)) : gaussianCoefficientMeasure.map (fun g : ℕ → ℝ => g j.val) = gaussianReal 0 1 :=
    (gaussianCoefficient_hasLaw j.val).map_eq
  refine ⟨measurable_pi_lambda _ hMeas, ?_⟩
  have hh := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hMeas j).aemeasurable)).mp hInd
  simpa only [hEach] using hh

def finiteGaussianPathPositiveGrid (n : ℕ) (S : Finset ℝ) : Set (ℕ → ℝ) :=
  (fun g : ℕ → ℝ => fun j : Fin (n + 1) => g j.val) ⁻¹' finiteGaussianPositiveGrid n S

theorem measurableSet_finiteGaussianPathPositiveGrid (n : ℕ) (S : Finset ℝ) :
    MeasurableSet (finiteGaussianPathPositiveGrid n S) :=
  (measurableSet_finiteGaussianPositiveGrid n S).preimage (gaussian_finite_prefix_preserving n).measurable

theorem finite_gaussian_positive_grid_association (n : ℕ) (S T : Finset ℝ)
    (hS : ∀ t ∈ S, 0 ≤ t) (hT : ∀ t ∈ T, 0 ≤ t) :
    gaussianCoefficientMeasure.real (finiteGaussianPathPositiveGrid n S) *
      gaussianCoefficientMeasure.real (finiteGaussianPathPositiveGrid n T) ≤
        gaussianCoefficientMeasure.real (finiteGaussianPathPositiveGrid n (S ∪ T)) := by
  classical
  have hInter : finiteGaussianPositiveGrid n S ∩ finiteGaussianPositiveGrid n T = finiteGaussianPositiveGrid n (S ∪ T) := by
    ext x
    simp only [finiteGaussianPositiveGrid, Set.mem_inter_iff, Set.mem_setOf_eq, Subtype.forall, Finset.mem_coe,
      Finset.mem_union, or_imp, forall_and]
  have hCorr := associated_increasing_events (finite_product_unit_associated (gaussianReal 0 1) (n + 1))
    (measurableSet_finiteGaussianPositiveGrid n S) (measurableSet_finiteGaussianPositiveGrid n T)
    (finiteGaussianPositiveGrid_upper n S hS) (finiteGaussianPositiveGrid_upper n T hT)
  rw [hInter] at hCorr
  simpa only [finiteGaussianPathPositiveGrid, (gaussian_finite_prefix_preserving n).measureReal_preimage
    (measurableSet_finiteGaussianPositiveGrid n S).nullMeasurableSet,
    (gaussian_finite_prefix_preserving n).measureReal_preimage (measurableSet_finiteGaussianPositiveGrid n T).nullMeasurableSet,
    (gaussian_finite_prefix_preserving n).measureReal_preimage (measurableSet_finiteGaussianPositiveGrid n (S ∪ T)).nullMeasurableSet] using hCorr

end KacSecondMomentLimitSet
