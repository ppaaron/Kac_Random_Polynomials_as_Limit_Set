import KacSecondMomentLimitSet.GaussianPositiveGridStationarity
import KacSecondMomentLimitSet.PositiveSignGrid

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

def gaussianPositiveInterval (a b : ℝ) : Set (ℕ → ℝ) :=
  {g | gaussianIntervalZeroCount a b g = 0 ∧ 0 < gaussianRegularProcess a g}

theorem measurableSet_gaussianPositiveInterval (a b : ℝ) : MeasurableSet (gaussianPositiveInterval a b) :=
  (measurableSet_eq_fun (measurable_gaussianIntervalZeroCount a b) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_gaussianRegularProcess a))

noncomputable def gaussianUniformGrid (a b : ℝ) (m : ℕ) : Finset ℝ :=
  (range (m+2)).image (gaussianGridPoint a b m)

theorem gaussian_positive_interval_grid_eventually_iff {a b : ℝ} (hab : a < b) :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ᶠ m : ℕ in atTop,
      g ∈ gaussianPositiveGrid (gaussianUniformGrid a b m) ↔ g ∈ gaussianPositiveInterval a b := by
  classical
  filter_upwards [gaussianGridSignCount_eventually_eq_ae hab, gaussianGrid_no_endpoint_zero_ae a b] with g hCount hNz
  filter_upwards [hCount] with m hm
  have hGrid : g ∈ gaussianPositiveGrid (gaussianUniformGrid a b m) ↔
      ∀ j ≤ m+1, 0 < gaussianRegularProcess (gaussianGridPoint a b m j) g := by
    simp only [gaussianPositiveGrid, Set.mem_setOf_eq, Subtype.forall, gaussianUniformGrid, Finset.mem_image,
      forall_exists_index, and_imp]
    constructor
    · intro h j hj
      exact h _ j (Finset.mem_range.mpr (by omega)) rfl
    · intro h t j hj he
      subst t
      exact h j (by have hh := Finset.mem_range.mp hj; omega)
  rw [hGrid, positive_sign_grid_iff _ (m+1) (fun j _ => hNz m j)]
  change (0 < gaussianRegularProcess (gaussianGridPoint a b m 0) g ∧ gaussianGridSignCount a b m g = 0) ↔ _
  rw [gaussianGridPoint_zero, hm]
  exact and_comm

theorem gaussian_positive_interval_probability_tendsto {a b : ℝ} (hab : a < b) :
    Tendsto (fun m => gaussianCoefficientMeasure.real (gaussianPositiveGrid (gaussianUniformGrid a b m)))
      atTop (𝓝 (gaussianCoefficientMeasure.real (gaussianPositiveInterval a b))) :=
  tendsto_measureReal_of_ae_eventually_mem_iff _ _ (fun m => measurableSet_gaussianPositiveGrid _)
    (measurableSet_gaussianPositiveInterval a b) (gaussian_positive_interval_grid_eventually_iff hab)

theorem gaussian_positive_intervals_association {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    gaussianCoefficientMeasure.real (gaussianPositiveInterval a b) *
      gaussianCoefficientMeasure.real (gaussianPositiveInterval c d) ≤
        gaussianCoefficientMeasure.real (gaussianPositiveInterval a b ∩ gaussianPositiveInterval c d) := by
  classical
  have hEq (S T : Finset ℝ) : gaussianPositiveGrid (S ∪ T) = gaussianPositiveGrid S ∩ gaussianPositiveGrid T := by
    ext g
    simp only [gaussianPositiveGrid, Set.mem_inter_iff, Set.mem_setOf_eq, Subtype.forall,
      Finset.mem_union, or_imp, forall_and]
  have hEventually : ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ᶠ m : ℕ in atTop,
      g ∈ gaussianPositiveGrid (gaussianUniformGrid a b m ∪ gaussianUniformGrid c d m) ↔
        g ∈ gaussianPositiveInterval a b ∩ gaussianPositiveInterval c d := by
    filter_upwards [gaussian_positive_interval_grid_eventually_iff hab,
      gaussian_positive_interval_grid_eventually_iff hcd] with g hg hk
    filter_upwards [hg, hk] with m hm hn
    rw [hEq, Set.mem_inter_iff, hm, hn, Set.mem_inter_iff]
  have hLimit := tendsto_measureReal_of_ae_eventually_mem_iff _ _
    (fun m => measurableSet_gaussianPositiveGrid _) ((measurableSet_gaussianPositiveInterval a b).inter
      (measurableSet_gaussianPositiveInterval c d)) hEventually
  exact le_of_tendsto_of_tendsto ((gaussian_positive_interval_probability_tendsto hab).mul
    (gaussian_positive_interval_probability_tendsto hcd)) hLimit
    (Eventually.of_forall (fun m => gaussian_positive_grid_association_any _ _))

theorem gaussian_positive_interval_translate_probability {a b : ℝ} (hab : a < b) (c : ℝ) :
    gaussianCoefficientMeasure.real (gaussianPositiveInterval (a+c) (b+c)) =
      gaussianCoefficientMeasure.real (gaussianPositiveInterval a b) := by
  classical
  have hGrid (m : ℕ) : gaussianUniformGrid (a+c) (b+c) m = (gaussianUniformGrid a b m).image (fun t => t+c) := by
    simp only [gaussianUniformGrid, Finset.image_image, Function.comp_def]
    congr 1
    funext j
    exact gaussianGridPoint_translate a b c m j
  have hEq (m : ℕ) : gaussianCoefficientMeasure.real (gaussianPositiveGrid (gaussianUniformGrid (a+c) (b+c) m)) =
      gaussianCoefficientMeasure.real (gaussianPositiveGrid (gaussianUniformGrid a b m)) := by
    rw [hGrid, gaussian_positive_grid_translate_probability]
  exact tendsto_nhds_unique (gaussian_positive_interval_probability_tendsto (by linarith : a+c < b+c))
    ((gaussian_positive_interval_probability_tendsto hab).congr (fun m => (hEq m).symm))

end KacSecondMomentLimitSet
