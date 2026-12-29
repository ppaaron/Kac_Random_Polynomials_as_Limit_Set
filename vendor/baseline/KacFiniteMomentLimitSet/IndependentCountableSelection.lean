import KacLimitSet2611.IndependentBlockLimsup

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace KacFiniteMomentLimitSet

theorem measurable_countable_fiber_event {ι Γ : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Γ]
    (E : ι → Set Γ) (hE : ∀ i, MeasurableSet (E i)) :
    MeasurableSet {p : ι × Γ | p.2 ∈ E p.1} := by
  have he : {p : ι × Γ | p.2 ∈ E p.1} = ⋃ i, ({i} : Set ι) ×ˢ E i := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · exact fun hp => ⟨p.1, rfl, hp⟩
    · rintro ⟨i, hi, hEi⟩
      simpa only [hi] using hEi
  rw [he]
  exact MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod (hE i))

theorem independent_countable_selection_probability_le
    {Ω ι Γ : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Γ} [IsProbabilityMeasure μ]
    (select : Ω → ι) (hSelect : Measurable select)
    (Y : Ω → Γ) (hY : MeasurePreserving Y P μ) (hInd : IndepFun select Y P)
    (E : ι → Set Γ) (hE : ∀ i, MeasurableSet (E i))
    {r : ℝ} (hr : 0 ≤ r) (hBound : ∀ i, μ.real (E i) ≤ r) :
    MeasurableSet {sample | Y sample ∈ E (select sample)} ∧
      P.real {sample | Y sample ∈ E (select sample)} ≤ r := by
  let D : Set (ι × Γ) := {p | p.2 ∈ E p.1}
  have hD : MeasurableSet D := measurable_countable_fiber_event E hE
  have hPair : Measurable (fun sample => (select sample, Y sample)) := hSelect.prodMk hY.measurable
  have hMap := (indepFun_iff_map_prod_eq_prod_map_map hSelect.aemeasurable hY.measurable.aemeasurable).mp hInd
  rw [hY.map_eq] at hMap
  have hLaw : P {sample | Y sample ∈ E (select sample)} = ((P.map select).prod μ) D := by
    change P ((fun sample => (select sample, Y sample)) ⁻¹' D) = _
    rw [← Measure.map_apply hPair hD, hMap]
  letI : IsProbabilityMeasure (P.map select) := Measure.isProbabilityMeasure_map hSelect.aemeasurable
  have hProb : P {sample | Y sample ∈ E (select sample)} ≤ ENNReal.ofReal r := by
    calc
      _ = ((P.map select).prod μ) D := hLaw
      _ = ∫⁻ i, μ (E i) ∂P.map select := by rw [Measure.prod_apply hD]; rfl
      _ ≤ ∫⁻ _i : ι, ENNReal.ofReal r ∂P.map select :=
        lintegral_mono (fun i => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr (hBound i))
      _ = _ := by simp
  refine ⟨hD.preimage hPair, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hProb
  simpa only [ENNReal.toReal_ofReal hr] using h

theorem ae_eventually_no_independent_countable_selected_bad
    {Ω ι Γ : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Γ} [IsProbabilityMeasure μ]
    (select : ℕ → Ω → ι) (hSelect : ∀ b, Measurable (select b))
    (Y : ℕ → Ω → Γ) (hY : ∀ b, MeasurePreserving (Y b) P μ)
    (hInd : ∀ b, IndepFun (select b) (Y b) P)
    (E : ℕ → ι → Set Γ) (hE : ∀ b i, MeasurableSet (E b i))
    (r : ℕ → ℝ) (hr : ∀ b, 0 ≤ r b) (hSum : Summable r)
    (hBound : ∀ b i, μ.real (E b i) ≤ r b) :
    ∀ᵐ sample ∂P, ∀ᶠ b : ℕ in atTop, Y b sample ∉ E b (select b sample) := by
  have hBound' (b : ℕ) := (independent_countable_selection_probability_le
    (select b) (hSelect b) (Y b) (hY b) (hInd b) (E b) (hE b) (hr b) (hBound b)).2
  have hSummable : Summable (fun b => P.real {sample | Y b sample ∈ E b (select b sample)}) :=
    hSum.of_nonneg_of_le (fun _ => measureReal_nonneg) hBound'
  exact KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hSummable

end KacFiniteMomentLimitSet
