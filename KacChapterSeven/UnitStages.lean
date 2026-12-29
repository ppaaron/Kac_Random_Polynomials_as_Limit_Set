import KacChapterSeven.StageEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def Vstage (h : Path) (s : ℕ) := 1 + ∑ i ∈ Finset.range s, h i
def unitValue (h : Path) (s : ℕ) (w : LayerSpace) := stageValue s w / √(Vstage h s)
def unitLaw (h L : Path) (s : ℕ) := (layerSpaceLaw h L).map (unitValue h s)

theorem measurable_unit (h : Path) (s : ℕ) : Measurable (unitValue h s) :=
  (measurable_stage s).div_const _

theorem unitLaw_map (h L : Path) (s : ℕ) :
    unitLaw h L s = (stageLaw h L s).map (fun x => x / √(Vstage h s)) := by
  rw [stageLaw,Measure.map_map (by fun_prop) (measurable_stage s)]
  rfl

variable {h L : Path} (hp : SparseParameters h L)
include hp

theorem Vstage_lower (s : ℕ) : 1 ≤ Vstage h s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (step_h hp i).1.le)

theorem unit_probability (s : ℕ) : IsProbabilityMeasure (unitLaw h L s) := by
  letI := layerSpace_probability hp
  exact Measure.isProbabilityMeasure_map (measurable_unit h s).aemeasurable

theorem stage_square_integral (s : ℕ) :
    (∫ x, stageValue s x ^ 2 ∂layerSpaceLaw h L) = Vstage h s := by
  have ht := stage_square hp s
  rwa [stageLaw,integral_map (measurable_stage s).aemeasurable (by fun_prop)] at ht

theorem unit_mem (s : ℕ) : MemLp (unitValue h s) 2 (layerSpaceLaw h L) := by
  unfold unitValue
  simp only [div_eq_mul_inv]
  exact (stage_mem hp s).mul_const _

theorem unit_mean (s : ℕ) : (∫ x, unitValue h s x ∂layerSpaceLaw h L) = 0 := by
  unfold unitValue
  rw [integral_div,stage_mean hp,zero_div]

theorem unit_square (s : ℕ) : (∫ x, unitValue h s x ^ 2 ∂layerSpaceLaw h L) = 1 := by
  have hv := zero_lt_one.trans_le (Vstage_lower hp s)
  simp only [unitValue, div_pow, Real.sq_sqrt hv.le]
  rw [integral_div,stage_square_integral hp,div_self hv.ne']

theorem unit_standard (s : ℕ) :
    FiniteSecondMoment (unitLaw h L s) ∧ KacSecondMomentLimitSet.Standardized (unitLaw h L s) := by
  refine ⟨(integrable_map_measure (by fun_prop)
    (measurable_unit h s).aemeasurable).mpr (unit_mem hp s).integrable_sq, ?_, ?_⟩
  · rw [unitLaw,integral_map (measurable_unit h s).aemeasurable (by fun_prop)]
    exact unit_mean hp s
  · rw [unitLaw,integral_map (measurable_unit h s).aemeasurable (by fun_prop)]
    exact unit_square hp s

theorem stage_diff_square (s : ℕ) :
    (∫ x, (stageValue (s+1) x - stageValue s x)^2 ∂layerSpaceLaw h L) = h s := by
  letI := product_probability hp
  simp only [stageValue,partialLayers,Finset.sum_range_succ,← add_assoc,add_sub_cancel_left]
  change (∫ x : LayerSpace, x.2 s ^ 2 ∂(gaussianReal 0 1).prod (sparseProduct h L)) = _
  rw [integral_fun_snd (fun x : Path => x s ^ 2),sparse_second_coord hp]
  simp

end KacChapterSeven
