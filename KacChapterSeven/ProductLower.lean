import KacChapterSeven.MarkCoins

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem sections_lower {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} (ha : MeasurableSet A) {E : Set (X × Y)} (he : MeasurableSet E)
    {p : ℝ} (hp : 0 ≤ p) (hs : ∀ᵐ x ∂μ, x ∈ A → p ≤ ν.real (Prod.mk x ⁻¹' E)) :
    μ.real A * p ≤ (μ.prod ν).real E := by
  have hh : (∫⁻ x, A.indicator (fun _ => ENNReal.ofReal p) x ∂μ) ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply he]
    apply lintegral_mono_ae
    filter_upwards [hs] with x hx
    by_cases h : x ∈ A
    · simpa only [Set.indicator_of_mem h] using
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (hx h)
    · simp only [Set.indicator_of_notMem h,zero_le]
  rw [lintegral_indicator ha,setLIntegral_const] at hh
  have hv := ENNReal.toReal_mono (measure_ne_top _ _) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp,mul_comm] at hv
  exact hv

theorem difference_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (E F : Set X) :
    μ.real E - μ.real F ≤ μ.real (E \ F) := by
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono (fun x h => by by_cases hf : x ∈ F <;> first | exact Or.inr hf | exact Or.inl ⟨h,hf⟩)

theorem strongWinner_meas (s : Finset ℕ) (w : Path) (z : ℝ) :
    MeasurableSet {x | strongWinner s w z x} := by
  simp only [strongWinner,setOf_exists,setOf_and]
  refine MeasurableSet.iUnion (fun j => (MeasurableSet.const _).inter
    ((raceWin_meas _ _ _).inter ((measurableSet_le ?_ measurable_const).inter
      (measurableSet_lt ?_ measurable_const))))
  · unfold raceTime; fun_prop
  · unfold runnerMass runner ratioTerm raceTime; fun_prop

end KacChapterSeven
