import KacChapterSeven.FiniteStage

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- Forget all coordinates from n onward. -/
def cut (n : ℕ) (x : ℕ → ℝ) := fun i => if i < n then x i else 0

theorem cut_meas (n : ℕ) : Measurable (cut n) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i < n
  · simpa only [cut, if_pos hi] using (measurable_pi_apply (X := fun _ : ℕ => ℝ) i)
  · simp only [cut, if_neg hi]
    exact measurable_const

theorem cut_law {h L M : ℕ → ℝ} (hp : SparseParameters h L) (hq : SparseParameters h M)
    {n : ℕ} (hL : ∀ i < n, L i = M i) :
    (sparseProduct h L).map (cut n) = (sparseProduct h M).map (cut n) := by
  letI := step_probability hp
  letI := step_probability hq
  let f := fun i (x : ℝ) => if i < n then x else 0
  have hf : ∀ i, Measurable (f i) := by
    intro i
    by_cases hi : i < n <;> simp only [f, hi, ↓reduceIte] <;> fun_prop
  unfold sparseProduct cut
  rw [Measure.infinitePi_map_pi _ hf, Measure.infinitePi_map_pi _ hf]
  congr 1
  funext i
  by_cases hi : i < n
  · rw [hL i hi]
  · simp only [f, if_neg hi, Measure.map_const, measure_univ]

theorem stage_local {h L M : ℕ → ℝ} (hp : SparseParameters h L) (hq : SparseParameters h M)
    {n : ℕ} (hL : ∀ i < n, L i = M i) : stageLaw h L n = stageLaw h M n := by
  have step (A : ℕ → ℝ) (ha : SparseParameters h A) :
      stageLaw h A n = ((gaussianReal 0 1).prod ((sparseProduct h A).map (cut n))).map (stageValue n) := by
    letI := product_probability ha
    have he := Measure.map_prod_map (gaussianReal 0 1) (sparseProduct h A) measurable_id (cut_meas n)
    rw [Measure.map_id] at he
    rw [he, Measure.map_map (measurable_stage n) (measurable_id.prodMap (cut_meas n))]
    apply Measure.map_congr
    filter_upwards with w
    simp only [Function.comp_apply, stageValue, Prod.map_fst, Prod.map_snd, id_eq, partialLayers]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [cut,Finset.mem_range.mp hi]
  rw [step L hp, step M hq, cut_law hp hq hL]

end KacChapterSeven
