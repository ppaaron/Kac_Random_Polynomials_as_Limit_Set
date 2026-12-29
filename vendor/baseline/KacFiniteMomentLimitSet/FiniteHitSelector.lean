import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

attribute [local instance] Classical.propDecidable

noncomputable def finiteBitHitChoice {ι : Type*} [Inhabited ι] (bits : ι → Bool) : ι :=
  if h : ∃ i, bits i = true then Classical.choose h else default

theorem finiteBitHitChoice_spec {ι : Type*} [Inhabited ι] (bits : ι → Bool)
    (h : ∃ i, bits i = true) : bits (finiteBitHitChoice bits) = true := by
  simp only [finiteBitHitChoice, dif_pos h]
  exact Classical.choose_spec h

noncomputable def finiteHitSelector {Γ ι : Type*} [Inhabited ι] (E : ι → Set Γ) (g : Γ) : ι :=
  finiteBitHitChoice (fun i => decide (g ∈ E i))

theorem finiteHitSelector_spec {Γ ι : Type*} [Inhabited ι] (E : ι → Set Γ) (g : Γ)
    (h : ∃ i, g ∈ E i) : g ∈ E (finiteHitSelector E g) := by
  have hBits : ∃ i, decide (g ∈ E i) = true := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp only [hi, decide_true]⟩
  have hChoice := finiteBitHitChoice_spec (fun i => decide (g ∈ E i)) hBits
  exact of_decide_eq_true hChoice

theorem measurable_finiteHitSelector {Γ ι : Type*} [MeasurableSpace Γ] [Fintype ι]
    [Inhabited ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (E : ι → Set Γ) (hE : ∀ i, MeasurableSet (E i)) : Measurable (finiteHitSelector E) := by
  have hBits : Measurable (fun g : Γ => fun i => decide (g ∈ E i)) := by
    apply measurable_pi_lambda
    intro i
    have h : Measurable (fun g : Γ => if g ∈ E i then true else false) :=
      Measurable.ite (hE i) measurable_const measurable_const
    convert h using 1
  exact (measurable_of_countable (finiteBitHitChoice : (ι → Bool) → ι)).comp hBits

end KacFiniteMomentLimitSet
