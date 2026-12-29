import KacLimitSet2611.GaussianZeroSeriesBridge

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

/-- Hyperbolic coordinate of the square of tanh u. -/
def gapClock (u : ℝ) := Real.log (Real.cosh (2*u)) / 2

theorem exp_gapClock (u : ℝ) : Real.exp (2*gapClock u) = Real.cosh (2*u) := by
  rw [gapClock,mul_div_cancel₀ _ (two_ne_zero),Real.exp_log (Real.cosh_pos _)]

theorem gapClock_nonneg (u : ℝ) : 0 ≤ gapClock u :=
  div_nonneg (Real.log_nonneg (Real.one_le_cosh _)) (by norm_num)

theorem gapClock_bounds {u : ℝ} (hu : 0 ≤ u) : u-1 ≤ gapClock u ∧ gapClock u ≤ u := by
  have h : Real.exp (-(2*u)) ≤ Real.exp (2*u) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have h₁ : Real.exp (2*(u-1)) ≤ Real.exp (2*u)/2 := by
    rw [show 2*(u-1)=2*u-2 by ring,Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h₂
  have hl : Real.exp (2*(u-1)) ≤ Real.exp (2*gapClock u) := by
    rw [exp_gapClock,Real.cosh_eq]
    linarith [Real.exp_pos (-(2*u))]
  have hr : Real.exp (2*gapClock u) ≤ Real.exp (2*u) := by
    rw [exp_gapClock,Real.cosh_eq]
    linarith
  constructor <;> linarith only [Real.exp_le_exp.mp hl,Real.exp_le_exp.mp hr]

theorem gapClock_tanh (u : ℝ) : Real.tanh (gapClock u) = (Real.tanh u)^2 := by
  have hc := Real.cosh_pos u
  have hh : Real.tanh (gapClock u) = (Real.cosh (2*u)-1)/(Real.cosh (2*u)+1) := by
    rw [←exp_gapClock,Real.tanh_eq,Real.exp_neg,two_mul,Real.exp_add]
    have h := Real.exp_pos (gapClock u)
    field_simp
  rw [hh,Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh,div_pow,
    show Real.cosh u ^ 2 + Real.sinh u ^ 2 - 1 = 2*Real.sinh u ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq u],
    show Real.cosh u ^ 2 + Real.sinh u ^ 2 + 1 = 2*Real.cosh u ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq u]]
  field_simp

theorem gapClock_derivative (u : ℝ) : HasDerivAt gapClock (Real.tanh (2*u)) u := by
  have h := ((((hasDerivAt_id' u).const_mul (2:ℝ)).cosh.log (Real.cosh_pos _).ne').div_const 2)
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

theorem gapClock_strict : StrictMonoOn gapClock (Ici 0) := by
  intro u hu v _ huv
  have hh := Real.cosh_lt_cosh.mpr (show |2*u| < |2*v| by
    have : 0 ≤ u := hu
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*u),abs_of_nonneg (by linarith : 0 ≤ 2*v)]
    linarith)
  exact div_lt_div_of_pos_right (Real.log_lt_log (Real.cosh_pos _) hh) (by norm_num)

theorem gapClock_speed {u : ℝ} (hu : 1 ≤ u) :
    1/2 ≤ Real.tanh (2*u) ∧ Real.tanh (2*u) ≤ 1 ∧
    1-Real.tanh (2*u) ≤ 2*Real.exp (-u) := by
  have he : 3 ≤ Real.exp (2*u) := by linarith [Real.add_one_le_exp (2*u)]
  have hf : Real.exp (-(2*u)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have hg : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨?_,(Real.tanh_lt_one _).le,?_⟩
  · rw [Real.tanh_eq,le_div_iff₀ (by positivity)]
    linarith
  rw [Real.tanh_eq,sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith only [hf,show 1 ≤ Real.exp (2*u) + Real.exp (-(2*u)) by
    linarith [Real.exp_pos (-(2*u))], Real.exp_pos (-u)]

end KacChapterSeven
