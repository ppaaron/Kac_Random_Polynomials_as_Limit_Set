import KacSecondMomentLimitSet.UnitProductApproximation

set_option autoImplicit false

open MeasureTheory Set
open scoped symmDiff

namespace KacSecondMomentLimitSet

theorem intersection_probability_symmDiff_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B C D : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    |P.real (A ∩ B)-P.real (C ∩ D)| ≤ P.real (A ∆ C)+P.real (B ∆ D) := by
  have hSub : (A ∩ B) ∆ (C ∩ D) ⊆ (A ∆ C) ∪ (B ∆ D) := by
    intro x hx
    simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_union] at *
    tauto
  exact (abs_measureReal_sub_le_measureReal_symmDiff (hA.inter hB).nullMeasurableSet
    (hC.inter hD).nullMeasurableSet).trans
      ((measureReal_mono hSub).trans (measureReal_union_le _ _))

theorem product_probability_symmDiff_error
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A C : Set α} {B D : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    |μ.real A*ν.real B-μ.real C*ν.real D| ≤ μ.real (A ∆ C)+ν.real (B ∆ D) := by
  have hν : |ν.real B| ≤ 1 := by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hμ : |μ.real C| ≤ 1 := by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  exact (abs_product_sub_product_le_unit hν hμ).trans (add_le_add
    (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hC.nullMeasurableSet)
    (abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hD.nullMeasurableSet))

end KacSecondMomentLimitSet
