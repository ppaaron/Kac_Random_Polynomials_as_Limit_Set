import Mathlib

/-! Measurable zero-existence events for continuous nonnegative functions on a
compact separable parameter space. The dense subset lies in the actual space. -/

open MeasureTheory Set TopologicalSpace

namespace KacLimitSet2611

theorem measurable_continuous_parameter_iInf {T Ω : Type*}
    [TopologicalSpace T] [SeparableSpace T] [MeasurableSpace Ω]
    (F : T → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => F t ω))
    (hm : ∀ t, Measurable (F t)) : Measurable (fun ω => ⨅ t, F t ω) := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense T
  letI : Countable s := hs.to_subtype
  have h : Measurable (fun ω => ⨅ t : s, F t ω) := Measurable.iInf (fun t => hm t)
  have he : (fun ω => ⨅ t : s, F t ω) = (fun ω => ⨅ t, F t ω) := by
    funext ω
    exact hd.ciInf' (hc ω)
  rwa [he] at h

theorem exists_zero_iff_iInf_eq_zero {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : T → ℝ) (hc : Continuous f) (hn : ∀ t, 0 ≤ f t) :
    (∃ t, f t = 0) ↔ (⨅ t, f t) = 0 := by
  have hb : BddBelow (range f) := ⟨0, by rintro _ ⟨t,rfl⟩; exact hn t⟩
  constructor
  · rintro ⟨t,ht⟩
    exact le_antisymm ((ciInf_le hb t).trans_eq ht) (le_ciInf hn)
  · intro h
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    refine ⟨t, ?_⟩
    have he : (⨅ x, f x) = f t :=
      le_antisymm (ciInf_le hb t) (le_ciInf (fun x => ht (mem_univ x)))
    exact he.symm.trans h

theorem measurableSet_exists_zero_compact {T Ω : Type*}
    [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [MeasurableSpace Ω]
    (F : T → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => F t ω))
    (hm : ∀ t, Measurable (F t)) (hn : ∀ t ω, 0 ≤ F t ω) :
    MeasurableSet {ω | ∃ t, F t ω = 0} := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp only [IsEmpty.exists_iff, setOf_false, MeasurableSet.empty]
  · have he : {ω | ∃ t, F t ω = 0} = {ω | (⨅ t, F t ω) = 0} := by
      ext ω
      exact exists_zero_iff_iInf_eq_zero _ (hc ω) (fun t => hn t ω)
    rw [he]
    exact measurableSet_eq_fun (measurable_continuous_parameter_iInf F hc hm) measurable_const

end KacLimitSet2611
