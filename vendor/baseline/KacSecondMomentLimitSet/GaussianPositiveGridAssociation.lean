import KacSecondMomentLimitSet.FiniteGaussianPositiveGrid
import KacSecondMomentLimitSet.EventualSetProbability
import KacLimitSet2611.GaussianDerivL2
import KacLimitSet2611.GaussianZeroIntervals

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

def gaussianPositiveGrid (S : Finset ℝ) : Set (ℕ → ℝ) :=
  {g | ∀ t : S, 0 < gaussianRegularProcess t.val g}

theorem measurableSet_gaussianPositiveGrid (S : Finset ℝ) : MeasurableSet (gaussianPositiveGrid S) := by
  have hEq : gaussianPositiveGrid S = ⋂ t : S, {g | 0 < gaussianRegularProcess t.val g} := by ext g; simp [gaussianPositiveGrid]
  rw [hEq]
  exact MeasurableSet.iInter (fun t => measurableSet_lt measurable_const (measurable_gaussianRegularProcess t.val))

theorem eventually_pos_iff_of_tendsto_nonzero {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (ha : a ≠ 0) : ∀ᶠ n : ℕ in atTop, 0 < f n ↔ 0 < a := by
  by_cases hPos : 0 < a
  · filter_upwards [hf.eventually (eventually_gt_nhds hPos)] with n hn
    exact iff_of_true hn hPos
  · have hNeg : a < 0 := lt_of_le_of_ne (le_of_not_gt hPos) ha
    filter_upwards [hf.eventually (eventually_lt_nhds hNeg)] with n hn
    exact iff_of_false (not_lt.mpr hn.le) hPos

theorem finiteGaussianSechValue_tendsto_ae (t : ℝ) :
    ∀ᵐ g ∂gaussianCoefficientMeasure,
      Tendsto (fun n => finiteGaussianSechValue n t (fun j => g j.val)) atTop (𝓝 (gaussianRegularProcess t g)) := by
  filter_upwards [gaussianSechSeries_ae_hasSum t, gaussianSechL2_ae_regular t] with g hSum hRegular
  have hSumRegular : HasSum (fun j : ℕ => sechFeature j t * g j) (gaussianRegularProcess t g) := by
    change HasSum (fun j : ℕ => sechFeature j t * g j) (gaussianSechL2 t g) at hSum
    rwa [hRegular] at hSum
  have hLimit := hSumRegular.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hIdentity (n : ℕ) : finiteGaussianSechValue n t (fun j => g j.val) =
      ∑ j ∈ range (n + 1), sechFeature j t * g j := Fin.sum_univ_eq_sum_range (fun j => sechFeature j t * g j) (n + 1)
  simpa only [hIdentity, Function.comp_apply] using hLimit

theorem gaussian_positive_grid_partial_eventually_iff (S : Finset ℝ) :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ᶠ n : ℕ in atTop,
      g ∈ finiteGaussianPathPositiveGrid n S ↔ g ∈ gaussianPositiveGrid S := by
  have hAll : ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ t : S, ∀ᶠ n : ℕ in atTop,
      0 < finiteGaussianSechValue n t.val (fun j => g j.val) ↔ 0 < gaussianRegularProcess t.val g := by
    apply ae_all_iff.mpr
    intro t
    filter_upwards [finiteGaussianSechValue_tendsto_ae t.val, gaussianRegularProcess_ne_zero_ae t.val] with g hLimit hNonzero
    exact eventually_pos_iff_of_tendsto_nonzero hLimit hNonzero
  filter_upwards [hAll] with g hg
  have hAllN := (Finset.eventually_all (univ : Finset S)).mpr (fun t _ => hg t)
  filter_upwards [hAllN] with n hn
  change (∀ t : S, 0 < finiteGaussianSechValue n t.val (fun j => g j.val)) ↔ (∀ t : S, 0 < gaussianRegularProcess t.val g)
  exact forall_congr' (fun t => hn t (mem_univ t))

theorem gaussian_positive_grid_probability_tendsto (S : Finset ℝ) :
    Tendsto (fun n => gaussianCoefficientMeasure.real (finiteGaussianPathPositiveGrid n S))
      atTop (𝓝 (gaussianCoefficientMeasure.real (gaussianPositiveGrid S))) :=
  tendsto_measureReal_of_ae_eventually_mem_iff _ _ (fun n => measurableSet_finiteGaussianPathPositiveGrid n S)
    (measurableSet_gaussianPositiveGrid S) (gaussian_positive_grid_partial_eventually_iff S)

theorem gaussian_positive_grid_association (S T : Finset ℝ)
    (hS : ∀ t ∈ S, 0 ≤ t) (hT : ∀ t ∈ T, 0 ≤ t) :
    gaussianCoefficientMeasure.real (gaussianPositiveGrid S) * gaussianCoefficientMeasure.real (gaussianPositiveGrid T) ≤
      gaussianCoefficientMeasure.real (gaussianPositiveGrid (S ∪ T)) := by
  exact le_of_tendsto_of_tendsto ((gaussian_positive_grid_probability_tendsto S).mul (gaussian_positive_grid_probability_tendsto T))
    (gaussian_positive_grid_probability_tendsto (S ∪ T))
    (Eventually.of_forall (fun n => finite_gaussian_positive_grid_association n S T hS hT))

end KacSecondMomentLimitSet
