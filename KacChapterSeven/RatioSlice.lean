import KacChapterSeven.RatioCap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem refresh_compare {f g : Path → ℝ} (i : ℕ) (hf : Integrable f clocks)
    (hg : Integrable g clocks)
    (h : ∀ x : Path, (∀ j, 0 < x j) → Integrable (fun y => g (Function.update x i y)) markExp →
      (∫ y, f (Function.update x i y) ∂markExp) ≤
        ∫ y, g (Function.update x i y) ∂markExp) :
    (∫ x, f x ∂clocks) ≤ ∫ x, g x ∂clocks := by
  have hp := refresh_preserving markExp i
  have h₁ := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have h₂ := (hp.integrable_comp hg.aestronglyMeasurable).mpr hg
  unfold clocks
  rw [refresh_integral i hf,refresh_integral i hg]
  apply integral_mono_ae h₁.integral_prod_left h₂.integral_prod_left
  filter_upwards [clocks_positive,h₂.prod_right_ae] with x hx hi
  exact h x hx hi

theorem ratio_slice {D : ℕ} (hD : 0 < D) {z L M : ℝ} (hz : 0 < z)
    (hl : 0 ≤ L) (hm : 0 < M) {f g : ℝ → ℝ} (hg : Integrable g markExp)
    (ha : ∀ y > 0, f y = 0 ∨ (z < y ∧ 1-L ≤ ratioTerm D z y ∧ f y = M*ratioTerm D z y))
    (hb : ∀ y > 0, (Ioi z).indicator (fun _ => M*(z/D*L)) y ≤ g y) :
    (∫ y, f y ∂markExp) ≤ ∫ y, g y ∂markExp := by
  have hu := ratio_cap hD hz hl (fun y => f y/M) (by
    intro y hy
    dsimp only
    rcases ha y hy with he|⟨h₁,h₂,h₃⟩
    · exact Or.inl (by rw [he,zero_div])
    · exact Or.inr ⟨h₁,h₂,by rw [h₃,mul_div_cancel_left₀ _ hm.ne']⟩)
  rw [integral_div,div_le_iff₀ hm] at hu
  apply hu.trans
  apply le_trans _ (integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi) hg
    (markExp_positive.mono hb))
  rw [integral_indicator_const _ measurableSet_Ioi,markExp_tail hz.le,smul_eq_mul]
  apply le_of_eq
  ring

end KacChapterSeven
