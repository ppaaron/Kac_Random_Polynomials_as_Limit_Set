import KacFiniteMomentLimitSet.FiniteComplexGrid

set_option autoImplicit false

/-! A quantitative finite-grid upgrade from pointwise tails to a uniform
complex-rectangle tail. The Lipschitz bound may hold almost surely. -/

open MeasureTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem complex_rectangle_supremum_tail {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] (F : Ω → ℂ → ℂ)
    {a b h δ M ε p : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hApprox : 2 * M * δ ≤ ε / 2)
    (hLip : ∀ᵐ ω ∂ R, ∀ z, z.re ∈ Icc a b ∧ |z.im| ≤ h →
      ∀ w, w.re ∈ Icc a b ∧ |w.im| ≤ h → ‖F ω z - F ω w‖ ≤ M * ‖z - w‖)
    (hTail : ∀ z, z.re ∈ Icc a b ∧ |z.im| ≤ h → R.real {ω | ε / 2 < ‖F ω z‖} ≤ p) :
    R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε < ‖F ω z‖} ≤
      (((⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) : ℕ) : ℝ) * p := by
  classical
  let P := complexRectangleGrid a b h δ
  let E : P → Set Ω := fun w => {ω | ε / 2 < ‖F ω w‖}
  have hUnion : R.real (⋃ w : P, E w) ≤ (P.card : ℝ) * p := by
    calc
      _ ≤ ∑ w : P, R.real (E w) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _w : P, p := sum_le_sum (fun w _ => hTail w (complexRectangleGrid_mem hab hh hδ.le w.property))
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hSub : {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε < ‖F ω z‖} ≤ᵐ[R] ⋃ w : P, E w := by
    filter_upwards [hLip] with ω hω
    intro hBad
    obtain ⟨z, hzRe, hzIm, hBad⟩ := hBad
    obtain ⟨w, hw, hDist⟩ := complexRectangleGrid_cover hδ ⟨hzRe, hzIm⟩
    have hwRect := complexRectangleGrid_mem hab hh hδ.le hw
    by_contra hNot
    have hGrid : ‖F ω w‖ ≤ ε / 2 := by
      apply le_of_not_gt
      intro h
      exact hNot (mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩)
    have hDiff := hω z ⟨hzRe, hzIm⟩ w hwRect
    have hNorm : ‖F ω z‖ ≤ ‖F ω z - F ω w‖ + ‖F ω w‖ := by
      calc
        _ = ‖(F ω z - F ω w) + F ω w‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hDist' := mul_le_mul_of_nonneg_left hDist hM
    have hError : ‖F ω z‖ ≤ ε := by nlinarith only [hNorm, hDiff, hGrid, hDist', hApprox]
    exact (not_lt_of_ge hError) hBad
  have hMono : R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε < ‖F ω z‖} ≤ R.real (⋃ w : P, E w) :=
    ENNReal.toReal_mono (measure_ne_top R _) (measure_mono_ae hSub)
  exact (hMono.trans hUnion).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (complexRectangleGrid_card a b h δ)) hp)

end KacFiniteMomentLimitSet
