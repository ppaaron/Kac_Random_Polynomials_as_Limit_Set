import Mathlib.MeasureTheory.Measure.Regular

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem measurable_exception_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ E : Set α, MeasurableSet E ∧ μ E = 0 ∧ ∀ x ∉ E, P x := by
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset μ {x | ¬ P x}
  refine ⟨E, hMeas, hMeasure.trans (ae_iff.mp hP), ?_⟩
  intro x hx
  exact Classical.byContradiction (fun h => hx (hSub h))

end KacFiniteMomentLimitSet
