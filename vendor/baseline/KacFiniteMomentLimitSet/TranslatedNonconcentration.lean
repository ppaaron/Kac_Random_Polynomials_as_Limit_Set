import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem interval_nonconcentration_subtract
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {r p : ℝ}
    (hGap : ∀ z : ℝ, (P.map X).real (Icc (z - r) (z + r)) ≤ 1 - p) (c : ℝ) :
    ∀ z : ℝ, (P.map (fun ω => X ω - c)).real (Icc (z - r) (z + r)) ≤ 1 - p := by
  intro z
  rw [map_measureReal_apply (hX.sub_const c) measurableSet_Icc]
  have hBase := hGap (z + c)
  rw [map_measureReal_apply hX measurableSet_Icc] at hBase
  have hEq : (fun ω => X ω - c) ⁻¹' Icc (z - r) (z + r) =
      X ⁻¹' Icc (z + c - r) (z + c + r) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  rw [hEq]
  exact hBase

end KacFiniteMomentLimitSet
