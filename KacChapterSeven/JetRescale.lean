import KacChapterSeven.FreshLayer
import KacFiniteMomentLimitSet.FilteredJetExponentialRate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacFiniteMomentLimitSet

theorem jet_rescale {γ t h p r D : ℝ}
    (ht : 0 < t) (hp : 0 < p) (hr : 0 < r) (hd : 0 ≤ D)
    (hl : 1 ≤ 8*(r*√p)*Real.exp (γ*h/4)) :
    60/((1-Real.exp (-(1/4:ℝ)))*√p) *
      (√t+D*Real.exp (-γ*h/2)/r) ≤
    (60/(1-Real.exp (-(1/4:ℝ)))) *
      (√(t/p)+D*Real.exp (-(γ/2)*h/2)/(1/8)) := by
  have h₀ : 0 < 1-Real.exp (-(1/4:ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [←div_div,div_mul_eq_mul_div,mul_div_assoc,add_div,←Real.sqrt_div ht.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  have h : Real.exp (-γ*h/2) ≤ 8 * (r*√p) * Real.exp (-(γ/2)*h/2) := by
    have he := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-γ*h/2)).le
    rw [one_mul,mul_assoc (8*_ : ℝ),←Real.exp_add,
      show γ*h/4 + -γ*h/2 = -(γ/2)*h/2 by ring] at he
    exact he
  have := mul_le_mul_of_nonneg_left h hd
  field_simp at this ⊢
  linarith only [this]

theorem variable_jet_rate {η γ L : ℝ} (b : ℝ) (hη : 0 < η) (hγ : 0 < γ) (hL : 0 < L) :
    ∃ T > 0, ∃ H ≥ 1, ∀ t h r p : ℝ, 0 < t → 0 < r → 0 < p →
      t/p ≤ T → H ≤ h → 1 ≤ 8*(r*√p)*Real.exp (γ*h/4) →
      Real.exp (1/2) *
        ((60/((1-Real.exp (-(1/4:ℝ)))*√p)) *
          (√t+((√(η*h)*√(η*(b+1)))*h*Real.exp (-γ*h/2))/r)) ^ ⌊η*h⌋₊ ≤
            Real.exp (-(L*h)) := by
  have hd : 0 < 1-Real.exp (-(1/4:ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨T,hT,H,hH,hu⟩ := exists_jet_box_numeric_exponential_rate (b:=b)
    (by positivity : 0 < 60/(1-Real.exp (-(1/4:ℝ)))) hη (half_pos hγ)
    (by norm_num : (0:ℝ) < 1/8) hL
  refine ⟨T,hT,H,hH,?_⟩
  intro t h r p ht hr hp ht' hh hl
  apply le_trans _ (hu _ _ (by positivity) ht' hh)
  have hh' : 0 < h := by linarith only [hH,hh]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (jet_rescale ht hp hr (by positivity) hl) _) (Real.exp_pos _).le

end KacChapterSeven
