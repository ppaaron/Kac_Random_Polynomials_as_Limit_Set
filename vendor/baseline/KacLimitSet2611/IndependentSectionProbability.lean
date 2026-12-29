import Mathlib

/-! A uniform bound on independent sections propagates through any
measurable restriction on the other coordinate. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem measureReal_prod_inter_le_of_section
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set α) (E : Set (α×β)) (hA : MeasurableSet A) (hE : MeasurableSet E)
    {c : ℝ} (hc : 0≤c) (h : ∀ x∈A,ν.real (Prod.mk x ⁻¹' E)≤c) :
    (μ.prod ν).real ((A×ˢ (Set.univ : Set β))∩E) ≤ c*μ.real A := by
  let F := (A×ˢ (Set.univ : Set β))∩E
  have hF : MeasurableSet F := (hA.prod MeasurableSet.univ).inter hE
  have hs : ∀ x, ν (Prod.mk x ⁻¹' F)≤A.indicator (fun _ => ENNReal.ofReal c) x := by
    intro x
    by_cases hx : x∈A
    · have he : Prod.mk x ⁻¹' F=Prod.mk x ⁻¹' E := by ext y; simp [F,hx]
      rw [he,Set.indicator_of_mem hx]
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal (h x hx)
    · have he : Prod.mk x ⁻¹' F=∅ := by ext y; simp [F,hx]
      rw [he,measure_empty,Set.indicator_of_notMem hx]
  have hP : (μ.prod ν) F ≤ ENNReal.ofReal c*μ A := by
    rw [Measure.prod_apply hF]
    refine (lintegral_mono hs).trans_eq ?_
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hP).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,measureReal_def]

theorem measureReal_joint_inter_le_of_indepFun_section
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    (A : Set α) (E : Set (α×β)) (hA : MeasurableSet A) (hE : MeasurableSet E)
    {c : ℝ} (hc : 0≤c) (h : ∀ x∈A,(μ.map Y).real (Prod.mk x ⁻¹' E)≤c) :
    μ.real {ω | X ω∈A ∧ (X ω,Y ω)∈E} ≤ c*μ.real (X⁻¹' A) := by
  let F := (A×ˢ (Set.univ : Set β))∩E
  have hF : MeasurableSet F := (hA.prod MeasurableSet.univ).inter hE
  have he : {ω | X ω∈A ∧ (X ω,Y ω)∈E}=(fun ω => (X ω,Y ω))⁻¹' F := by
    ext ω
    simp [F]
  rw [he,←map_measureReal_apply (hX.prodMk hY) hF,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
    ←map_measureReal_apply hX hA]
  exact measureReal_prod_inter_le_of_section (μ.map X) (μ.map Y) A E hA hE hc h

end KacLimitSet2611

