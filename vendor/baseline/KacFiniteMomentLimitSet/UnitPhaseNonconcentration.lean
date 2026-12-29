import KacFiniteMomentLimitSet.UnitPhaseCoefficients

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem interval_nonconcentration_unit_multiply
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {r p α : ℝ} (hα : |α| = 1)
    (hGap : ∀ z : ℝ, (P.map X).real (Icc (z - r) (z + r)) ≤ 1 - p) :
    ∀ z : ℝ, (P.map (fun ω => α * X ω)).real (Icc (z - r) (z + r)) ≤ 1 - p := by
  have hSq : α ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  have hProduct : (α - 1) * (α + 1) = 0 := by nlinarith only [hSq]
  rcases mul_eq_zero.mp hProduct with hOne | hNeg
  · have hαOne : α = 1 := by linarith only [hOne]
    simpa only [hαOne, one_mul] using hGap
  · have hαNeg : α = -1 := by linarith only [hNeg]
    intro z
    rw [map_measureReal_apply (measurable_const.mul hX) measurableSet_Icc]
    have hBase := hGap (-z)
    rw [map_measureReal_apply hX measurableSet_Icc] at hBase
    have hEq : (fun ω => α * X ω) ⁻¹' Icc (z - r) (z + r) =
        X ⁻¹' Icc (-z - r) (-z + r) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Icc, hαNeg, neg_one_mul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
    rw [hEq]
    exact hBase

theorem phaseCoefficientArray_interval_nonconcentration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (α : ℕ → ℝ) (hα : ∀ i, |α i| = 1)
    {r p : ℝ} (hGap : ∀ i z, (P.map (X i)).real (Icc (z - r) (z + r)) ≤ 1 - p) :
    ∀ i z, (P.map (phaseCoefficientArray X α i)).real (Icc (z - r) (z + r)) ≤ 1 - p :=
  fun i => interval_nonconcentration_unit_multiply (hX i) (hα i) (hGap i)

end KacFiniteMomentLimitSet
