import KacChapterSeven.SparseDistribution
import KacSecondMomentLimitSet.MainTheorem

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def partialLayers (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ s ∈ Finset.range n, x s

def stageValue (n : ℕ) (w : LayerSpace) : ℝ := w.1 + partialLayers n w.2

def stageLaw (h L : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  (layerSpaceLaw h L).map (stageValue n)

theorem measurable_stage (n : ℕ) : Measurable (stageValue n) :=
  measurable_fst.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)

variable {h L : ℕ → ℝ} (hp : SparseParameters h L)
include hp

theorem layerSpace_probability : IsProbabilityMeasure (layerSpaceLaw h L) := by
  letI := product_probability hp
  change IsProbabilityMeasure ((gaussianReal 0 1).prod (sparseProduct h L))
  infer_instance

theorem stage_probability (n : ℕ) : IsProbabilityMeasure (stageLaw h L n) := by
  letI := layerSpace_probability hp
  exact Measure.isProbabilityMeasure_map (measurable_stage n).aemeasurable

theorem partial_mem (n : ℕ) : MemLp (partialLayers n) 2 (sparseProduct h L) :=
  memLp_finset_sum _ (fun i _ => sparse_coord_memLp hp i (by norm_num) (by norm_num))

theorem partial_mean (n : ℕ) : (∫ x, partialLayers n x ∂sparseProduct h L) = 0 := by
  unfold partialLayers
  rw [integral_finset_sum _ (f := fun i (x : ℕ → ℝ) => x i)
    (fun i _ => sparse_eval_integrable hp i (fun y => y) measurable_id)]
  simp [sparse_mean_coord hp]

theorem partial_variance (n : ℕ) :
    variance (partialLayers n) (sparseProduct h L) = ∑ i ∈ Finset.range n, h i := by
  letI := step_probability hp
  letI := product_probability hp
  have hi := iIndepFun_infinitePi (P := fun i => layerLaw (h i) (L i))
    (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  rw [variance_eq_sub (partial_mem hp n), partial_mean hp]
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, partialLayers]
  rw [finite_projection (X := fun i (x : ℕ → ℝ) => x i) (P := sparseProduct h L)
    hi (fun i => sparse_coord_memLp hp i (by norm_num) (by norm_num)) _ (fun i _ => sparse_mean_coord hp i)]
  simp_rw [sparse_second_coord hp]

theorem stage_mem (n : ℕ) : MemLp (stageValue n) 2 (layerSpaceLaw h L) := by
  letI := product_probability hp
  exact ((IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_fst (ν := sparseProduct h L))).add
    ((partial_mem hp n).comp_measurePreserving measurePreserving_snd)

theorem stage_mean (n : ℕ) : (∫ w, stageValue n w ∂layerSpaceLaw h L) = 0 := by
  letI := product_probability hp
  have h1 : Integrable (fun w : LayerSpace => w.1) (layerSpaceLaw h L) :=
    ((IsGaussian.memLp_id (gaussianReal 0 1) 1 (by norm_num)).comp_measurePreserving
      (measurePreserving_fst (ν := sparseProduct h L))).integrable le_rfl
  have h2 : Integrable (fun w : LayerSpace => partialLayers n w.2) (layerSpaceLaw h L) :=
    ((partial_mem hp n).comp_measurePreserving
      (measurePreserving_snd (μ := gaussianReal 0 1))).integrable (by norm_num)
  unfold stageValue
  rw [integral_add h1 h2]
  change (∫ w : LayerSpace, w.1 ∂(gaussianReal 0 1).prod (sparseProduct h L)) +
    (∫ w : LayerSpace, partialLayers n w.2 ∂(gaussianReal 0 1).prod (sparseProduct h L)) = 0
  rw [integral_fun_fst (fun y => y), integral_fun_snd, integral_id_gaussianReal, partial_mean hp]
  simp

theorem stage_square (n : ℕ) :
    (∫ y : ℝ, y^2 ∂stageLaw h L n) = 1 + ∑ i ∈ Finset.range n, h i := by
  letI := product_probability hp
  letI := layerSpace_probability hp
  have he := variance_add_prod (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num))
    (partial_mem hp n)
  change variance (stageValue n) (layerSpaceLaw h L) = _ at he
  rw [variance_id_gaussianReal, partial_variance hp, variance_eq_sub (stage_mem hp n), stage_mean hp] at he
  rw [stageLaw, integral_map (measurable_stage n).aemeasurable (by fun_prop)]
  simpa only [Pi.pow_apply, NNReal.coe_one, zero_pow (by norm_num : 2 ≠ 0), sub_zero] using he

/-- Apply the verified predecessor at a finite stage only. -/
theorem finite_stage_roots (n : ℕ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure (stageLaw h L n), FullConclusion ξ := by
  letI := stage_probability hp n
  apply paper_theorem_1_1
  · rw [Centered, stageLaw, integral_map (measurable_stage n).aemeasurable (by fun_prop)]
    exact stage_mean hp n
  · exact (integrable_map_measure (by fun_prop)
      (measurable_stage n).aemeasurable).mpr (stage_mem hp n).integrable_sq
  · rw [PositiveSecondMoment, stage_square hp]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (step_h hp i).1.le)

end KacChapterSeven
