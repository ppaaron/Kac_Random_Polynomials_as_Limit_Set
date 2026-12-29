import KacLimitSet2611.IndependentBlockLimsup

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem ae_eventually_of_eventually_summable_exceptions
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : ℕ → Ω → Prop) (r : ℕ → ℝ) (hSum : Summable r)
    (hExceptions : ∀ᶠ b : ℕ in atTop, ∃ E : Set Ω, P.real E ≤ r b ∧ ∀ sample ∉ E, Q b sample) :
    ∀ᵐ sample ∂P, ∀ᶠ b : ℕ in atTop, Q b sample := by
  classical
  let bad (b : ℕ) : Set Ω := {sample | ¬ Q b sample}
  have hBound : ∀ᶠ b : ℕ in atTop, ‖P.real (bad b)‖ ≤ r b := by
    filter_upwards [hExceptions] with b hb
    obtain ⟨E, hProb, hGood⟩ := hb
    have hSub : bad b ⊆ E := by
      intro sample hSample
      exact Classical.byContradiction (fun h => hSample (hGood sample h))
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)).trans hProb
  have hSummable : Summable (fun b => P.real (bad b)) := hSum.of_norm_bounded_eventually_nat hBound
  filter_upwards [KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hSummable] with sample hSample
  filter_upwards [hSample] with b hb
  exact Classical.byContradiction hb

end KacFiniteMomentLimitSet
