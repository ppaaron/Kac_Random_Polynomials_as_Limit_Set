import KacChapterSeven.MarkedIntegral

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

instance symmetricPart_finite (a : ℝ) : IsFiniteMeasure (symmetricPart a) :=
  isFiniteMeasure_of_le _ (symPart_le a)

instance finite_ofReal_smul (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal a • μ) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def markPart (w a : ℝ) := ENNReal.ofReal (w*alpha/2) • symmetricPart a

instance markPart_finite (w a : ℝ) : IsFiniteMeasure (markPart w a) := by
  unfold markPart
  infer_instance

theorem markPart_total {a w : ℝ} (hw : 0 < w) (ha : 0 ≤ a) :
    (markPart w a).real univ = w-clockCut w a := by
  have := alpha_pos
  rw [markPart,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  exact uniform_total hw ha

theorem simulation_lower {a w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (1-w) • ν + ENNReal.ofReal (1-w) • markPart w a ≤ simulated w 0 ν := by
  apply Measure.le_iff.mpr
  intro B hB
  let f := B.indicator (1 : ℝ → ℝ)
  have hm : Measurable f := measurable_one.indicator hB
  have hb (x : ℝ) : f x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ B <;> simp [f,hx]
  let F := f ∘ restoreCoord w 0
  have hi : Integrable F (ν.prod (markExp.prod markCoin)) := by
    apply Integrable.of_bound (hm.comp (restoreCoord_meas _ _)).aestronglyMeasurable 1
    exact ae_of_all _ fun z => by
      simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hb _).1]
      exact (hb _).2
  have h : (1-w)*ν.real B + (1-w)*(markPart w a).real B ≤ (simulated w 0 ν).real B := by
    have hp := alpha_pos
    rw [←integral_indicator_one hB,markPart,measureReal_def,Measure.smul_apply,
      smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←measureReal_def,
      ←integral_indicator_one hB,←integral_indicator_one hB]
    unfold simulated
    rw [integral_map (restoreCoord_meas w 0).aemeasurable hm.aestronglyMeasurable]
    change _ ≤ ∫ z, F z ∂ν.prod (markExp.prod markCoin)
    rw [integral_prod F hi]
    have hi' : Integrable f ν := (integrable_const (1:ℝ)).indicator hB
    have ht := integral_mono ((hi'.const_mul (1-w)).add
      (integrable_const ((1-w)*(w*alpha/2*(∫ x, f x ∂symmetricPart a)))))
      hi.integral_prod_left (restore_integral_lower hw ha hm hb)
    simp only [Pi.add_apply] at ht
    rw [integral_add (hi'.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul] at ht
    exact ht
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [←measureReal_def,measureReal_add_apply]
  simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hw')]
  exact h

theorem simulated_shift (w m : ℝ) (ν : Measure ℝ) :
    (simulated w 0 ν).map (fun x => x-m) = simulated w m ν := by
  rw [simulated,Measure.map_map (by fun_prop) (restoreCoord_meas _ _)]
  unfold simulated
  congr 1
  ext z
  simp [restoreCoord,restoreOne]

end KacChapterSeven
