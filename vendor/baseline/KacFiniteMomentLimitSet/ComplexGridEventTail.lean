import KacFiniteMomentLimitSet.ComplexGridSupremumTail

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem complex_rectangle_tail_on_good_event {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] (F : Ω → ℂ → ℂ) (E : Set Ω)
    {a b h δ M ε p : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hApprox : 2 * M * δ ≤ ε / 2)
    (hLip : ∀ ω ∈ E, ∀ z, z.re ∈ Icc a b ∧ |z.im| ≤ h →
      ∀ w, w.re ∈ Icc a b ∧ |w.im| ≤ h → ‖F ω z - F ω w‖ ≤ M * ‖z - w‖)
    (hTail : ∀ z, z.re ∈ Icc a b ∧ |z.im| ≤ h → R.real {ω | ε / 2 < ‖F ω z‖} ≤ p) :
    R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε < ‖F ω z‖} ≤
      R.real Eᶜ + (((⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) : ℕ) : ℝ) * p := by
  classical
  let H (ω : Ω) (z : ℂ) := if ω ∈ E then F ω z else 0
  have hHLip : ∀ᵐ ω ∂ R, ∀ z, z.re ∈ Icc a b ∧ |z.im| ≤ h →
      ∀ w, w.re ∈ Icc a b ∧ |w.im| ≤ h → ‖H ω z - H ω w‖ ≤ M * ‖z - w‖ := by
    apply ae_of_all
    intro ω z hz w hw
    by_cases hω : ω ∈ E
    · simpa only [H, if_pos hω] using hLip ω hω z hz w hw
    · simp only [H, if_neg hω, sub_self, norm_zero]
      positivity
  have hHTail (z : ℂ) (hz : z.re ∈ Icc a b ∧ |z.im| ≤ h) : R.real {ω | ε / 2 < ‖H ω z‖} ≤ p := by
    apply (measureReal_mono ?_).trans (hTail z hz)
    intro ω hBad
    change ε / 2 < ‖H ω z‖ at hBad
    change ε / 2 < ‖F ω z‖
    by_cases hω : ω ∈ E
    · simpa only [H, if_pos hω] using hBad
    · simp only [H, if_neg hω, norm_zero] at hBad
      linarith only [hBad, hε]
  have hH := complex_rectangle_supremum_tail H hab hh hδ hM hp hApprox hHLip hHTail
  have hSub : {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε < ‖F ω z‖} ⊆
      Eᶜ ∪ {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε < ‖H ω z‖} := by
    intro ω hBad
    by_cases hω : ω ∈ E
    · apply Or.inr
      simpa only [Set.mem_setOf_eq, H, if_pos hω] using hBad
    · exact Or.inl hω
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hH))

end KacFiniteMomentLimitSet
