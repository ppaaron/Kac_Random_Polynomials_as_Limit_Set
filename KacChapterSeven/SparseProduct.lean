import KacChapterSeven.SparseLayer
import KacLimitSet2611.ChernoffUpper

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def sparseProduct (h L : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun s => layerLaw (h s) (L s))

def sparseSum (x : ℕ → ℝ) : ℝ := ∑' s, x s

variable {h L : ℕ → ℝ} (hp : SparseParameters h L)
include hp

theorem step_h (s : ℕ) : h s ∈ Ioc (0:ℝ) 1 := ⟨(hp.1 s).1,(hp.1 s).2.1⟩

theorem step_L (s : ℕ) : 1 ≤ L s :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (hp.1 s).2.2

theorem step_probability (s : ℕ) : IsProbabilityMeasure (layerLaw (h s) (L s)) :=
  layer_probability (step_h hp s) (step_L hp s)

theorem product_probability : IsProbabilityMeasure (sparseProduct h L) := by
  letI := step_probability hp
  unfold sparseProduct
  infer_instance

theorem sparse_eval (s : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ => x s) (sparseProduct h L) (layerLaw (h s) (L s)) := by
  letI := step_probability hp
  exact measurePreserving_eval_infinitePi (fun s => layerLaw (h s) (L s)) s

theorem sparse_eval_int (s : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x s) ∂sparseProduct h L) = ∫ y, f y ∂layerLaw (h s) (L s) := by
  rw [← (sparse_eval hp s).map_eq, integral_map (sparse_eval hp s).measurable.aemeasurable
    hf.aestronglyMeasurable]

theorem sparse_eval_integrable (s : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun x => f (x s)) (sparseProduct h L) :=
  ((sparse_eval hp s).integrable_comp hf.aestronglyMeasurable).mpr (layer_integrable _ _ _)

theorem sparse_mean_coord (s : ℕ) :
    (∫ x, x s ∂sparseProduct h L) = 0 := by
  rw [sparse_eval_int hp s (fun y => y) measurable_id, layer_mean (step_h hp s) (step_L hp s)]

theorem sparse_second_coord (s : ℕ) :
    (∫ x, (x s)^2 ∂sparseProduct h L) = h s := by
  rw [sparse_eval_int hp s (fun y => y^2) (by fun_prop),
    layer_square (step_h hp s) (step_L hp s)]

theorem sparse_nonzero_prob (s : ℕ) :
    (sparseProduct h L).real {x | x s ≠ 0} = h s / L s ^ 2 := by
  have hm : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0:ℝ)).compl
  rw [← layer_nonzero (step_h hp s) (step_L hp s), ← (sparse_eval hp s).map_eq,
    measureReal_def, measureReal_def, Measure.map_apply (sparse_eval hp s).measurable hm]
  rfl

theorem sparse_nonzero_le (s : ℕ) :
    (sparseProduct h L).real {x | x s ≠ 0} ≤ (1/2:ℝ)^s := by
  have hl := step_L hp s
  have hl' := (hp.1 s).2.2
  rw [sparse_nonzero_prob hp, div_pow, one_pow]
  apply div_le_div₀ zero_le_one (step_h hp s).2 (by positivity)
  rw [pow_succ] at hl'
  nlinarith

theorem sparse_eventually_zero :
    ∀ᵐ x ∂sparseProduct h L, ∀ᶠ s in atTop, x s = 0 := by
  letI := product_probability hp
  have hs : Summable (fun s => (sparseProduct h L).real {x | x s ≠ 0}) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
      (fun _ => measureReal_nonneg) (sparse_nonzero_le hp)
  filter_upwards [ae_eventually_notMem_of_summable_measureReal (μ := sparseProduct h L)
    (E := fun s => {x | x s ≠ 0}) hs] with x hx
  exact hx.mono fun _ hn => not_not.mp hn

theorem sparse_eventually_zero_full :
    ∀ᵐ w ∂layerSpaceLaw h L, ∀ᶠ s in atTop, w.2 s = 0 := by
  letI := product_probability hp
  exact (measurePreserving_snd (μ := gaussianReal 0 1)).quasiMeasurePreserving.ae
    (sparse_eventually_zero hp)

theorem sparse_sum_limit :
    ∀ᵐ x ∂sparseProduct h L, Tendsto (fun n => ∑ i ∈ Finset.range n, x i) atTop (𝓝 (sparseSum x)) := by
  filter_upwards [sparse_eventually_zero hp] with x hx
  obtain ⟨n,hn⟩ := eventually_atTop.mp hx
  have hsum : Summable x :=
    summable_of_ne_finset_zero (s := Finset.range n) fun j hj =>
      hn j (le_of_not_gt fun h => hj (Finset.mem_range.mpr h))
  exact hsum.hasSum.tendsto_sum_nat

theorem sparse_sum_meas : AEMeasurable sparseSum (sparseProduct h L) :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (Finset.measurable_sum (Finset.range n) fun i _ => measurable_pi_apply i).aemeasurable)
    (sparse_sum_limit hp)

end KacChapterSeven
