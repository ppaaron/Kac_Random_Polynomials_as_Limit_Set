import KacChapterSeven.SplitCoefficients

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem section_tail {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set (α × β)} (he : MeasurableSet E)
    {F : Set β} (hf : MeasurableSet F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂Q, y ∉ F → P.real {x | (x,y) ∈ E} ≤ c) :
    (P.prod Q).real E ≤ c + Q.real F := by
  rw [measureReal_def,Measure.prod_apply_symm he]
  have hu : (∫⁻ y, P ((fun x => (x,y)) ⁻¹' E) ∂Q) ≤
       ∫⁻ y, ENNReal.ofReal c + F.indicator 1 y ∂Q := by
    apply lintegral_mono_ae
    filter_upwards [h] with y hy
    by_cases hF : y ∈ F
    · rw [Set.indicator_of_mem hF,Pi.one_apply]
      exact prob_le_one.trans (le_add_of_nonneg_left (by positivity))
    rw [Set.indicator_of_notMem hF,add_zero]
    have h' := ENNReal.ofReal_le_ofReal (hy hF)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
    exact h'
  rw [lintegral_add_left measurable_const,lintegral_indicator_one hf,lintegral_const,
    measure_univ,mul_one] at hu
  apply (ENNReal.toReal_mono (by finiteness) hu).trans
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal hc]
  exact le_rfl

end KacChapterSeven
