import KacChapterSeven.ExceptionalSets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

theorem stage_zero_null {V : ℝ} {ν : Measure ℝ} (hν : StageAtMost V ν) :
    ν {0} = 0 := by
  obtain ⟨h,L,s,hp,_,rfl⟩ := hν
  letI := product_probability hp
  unfold unitLaw
  rw [Measure.map_apply (measurable_unit h s) (measurableSet_singleton _)]
  change ((gaussianReal 0 1).prod (sparseProduct h L)) _ = _
  rw [Measure.prod_apply_symm ((measurableSet_singleton _).preimage (measurable_unit h s))]
  apply le_antisymm _ (zero_le _)
  refine le_trans (b := ∫⁻ _ : Path, (0:ℝ≥0∞) ∂sparseProduct h L) (lintegral_mono ?_) (by simp)
  intro y
  have hd : 0 < √(Vstage h s) := Real.sqrt_pos.mpr (zero_lt_one.trans_le (Vstage_lower hp s))
  apply le_trans (b := gaussianReal 0 1 {-partialLayers s y}) _ 
    (gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)).le
  apply measure_mono
  intro x hx
  change (x + partialLayers s y) / √(Vstage h s) = 0 at hx
  exact eq_neg_of_add_eq_zero_left ((div_eq_zero_iff.mp hx).resolve_right hd.ne')

theorem stage_initial_nonzero {V : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : StageAtMost V ν) : ExceptOn (iidCoefficientMeasure ν) 0 (fun x => x 0 ≠ 0) := by
  have he := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0
  exact (show ExceptOn ν 0 (fun x => x ≠ 0) from
    ⟨{0},by rw [measureReal_def, stage_zero_null hν, ENNReal.toReal_zero],fun _ h => h⟩).pull he

end KacChapterSeven
