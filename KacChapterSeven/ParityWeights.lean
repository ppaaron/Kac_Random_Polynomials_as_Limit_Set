import KacChapterSeven.GapClock

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def wMain (u : ℝ) := Real.exp (u - gapClock u) / √2

def wCross (u : ℝ) := Real.exp (-u - gapClock u) / √2

theorem gapClock_cosh (u : ℝ) : Real.cosh (gapClock u) =
    (Real.cosh u)^2 * Real.exp (-gapClock u) := by
  have h : Real.exp (gapClock u) = (2*(Real.cosh u)^2-1)*Real.exp (-gapClock u) := by
    rw [show 2*(Real.cosh u)^2-1 = Real.exp (2*gapClock u) by
      rw [exp_gapClock,Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq u],
      ←Real.exp_add,show 2*gapClock u + -gapClock u = gapClock u by ring]
  rw [Real.cosh_eq,h]
  ring

theorem wMain_cross (u : ℝ) : wMain u + wCross u =
    √2 * (Real.cosh (gapClock u)) / Real.cosh u ∧
    wMain u - wCross u = √2 * (Real.cosh (gapClock u)) * Real.tanh u / Real.cosh u := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc := Real.cosh_pos u
  unfold wMain wCross
  rw [gapClock_cosh,sub_eq_add_neg,sub_eq_add_neg (-u),Real.exp_add,Real.exp_add,
    Real.tanh_eq_sinh_div_cosh]
  constructor <;> field_simp <;> rw [he] <;>
    rw [←Real.cosh_add_sinh u,←Real.cosh_sub_sinh u] <;> ring

theorem parity_weight_sq (u : ℝ) : (wMain u)^2 + (wCross u)^2 = 1 := by
  unfold wMain wCross
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      ←Real.exp_nat_mul,←Real.exp_nat_mul]
  push_cast
  rw [mul_sub,mul_sub,Real.exp_sub,Real.exp_sub,exp_gapClock,mul_neg]
  have hh := Real.cosh_pos (2*u)
  field_simp
  rw [Real.cosh_eq]
  ring

theorem parity_weight_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ wMain u ∧ wMain u ≤ 1 ∧ 0 ≤ wCross u ∧ wCross u ≤ Real.exp (-u) ∧
    1 - wMain u ≤ Real.exp (-u) := by
  have hm : 0 ≤ wMain u := by unfold wMain; positivity
  have hc : 0 ≤ wCross u := by unfold wCross; positivity
  have he : wCross u ≤ Real.exp (-u) := by
    exact (div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2))).trans
      (Real.exp_le_exp.mpr (sub_le_self _ (gapClock_nonneg u)))
  have hh := parity_weight_sq u
  have h₁ : wMain u ≤ 1 := by nlinarith [sq_nonneg (wCross u)]
  have h₂ : wCross u ≤ 1 := he.trans (Real.exp_le_one_iff.mpr (by linarith))
  exact ⟨hm,h₁,hc,he,by nlinarith [mul_le_of_le_one_right hm h₁,mul_le_of_le_one_right hc h₂]⟩

theorem wMain_deriv (u : ℝ) :
    HasDerivAt wMain (wMain u*(1-Real.tanh (2*u))) u := by
  convert (((hasDerivAt_id' u).sub (gapClock_derivative u)).exp.div_const (√2)) using 1
  simp only [wMain, Pi.sub_apply]
  ring

theorem wCross_deriv (u : ℝ) :
    HasDerivAt wCross (wCross u*(-1-Real.tanh (2*u))) u := by
  convert (((hasDerivAt_id' u).neg.sub (gapClock_derivative u)).exp.div_const (√2)) using 1
  simp only [wCross, Pi.sub_apply, Pi.neg_apply]
  ring

end KacChapterSeven
