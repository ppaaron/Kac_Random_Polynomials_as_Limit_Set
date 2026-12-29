import KacChapterSeven.SparseLaw
import KacChapterSeven.GaussianSmoothing

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem sparse_smooth_symmetric {h L : ℕ → ℝ} (hp : SparseParameters h L) :
    SmoothSymmetric (sparseLaw h L) := by
  letI := product_probability hp
  letI := Measure.isProbabilityMeasure_map (sparse_sum_meas hp)
  refine ⟨sparse_symm hp, ⟨gaussianMixture ((sparseProduct h L).map sparseSum),
    gaussianMixture_smooth _, gaussianMixture_nn _, ?_⟩, fun _ => sparse_absolute_moments hp⟩
  exact (sparse_as_convolution hp).trans (gaussianMixture_density _)

theorem example_three_distribution {h L : ℕ → ℝ} (hp : SparseParameters h L) :
    (∀ᵐ w ∂layerSpaceLaw h L, ∀ᶠ s in atTop, w.2 s = 0) ∧
      HeavyLaw (sparseLaw h L) ∧ SmoothSymmetric (sparseLaw h L) :=
  ⟨sparse_eventually_zero_full hp, sparse_heavy hp, sparse_smooth_symmetric hp⟩

theorem unit_steps {L : ℕ → ℝ} (hl : ∀ s : ℕ, (2:ℝ)^(s+1) ≤ L s) :
    SparseParameters (fun _ => 1) L := by
  refine ⟨fun s => ⟨zero_lt_one, le_rfl, hl s⟩, ?_⟩
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ))

end KacChapterSeven
