import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The analytic generating variable for the scalar parameter q = z² - 1. -/
open Set Complex

namespace KacLimitSet2611

noncomputable def complexGeneratingParameter (q : ℂ) : ℂ :=
  Complex.exp (Complex.log (1+q)/2)

theorem complexGeneratingParameter_sq {q : ℂ} (hq : -1 < q.re) :
    complexGeneratingParameter q ^ 2 = 1+q := by
  have hn : (1:ℂ)+q ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at he
    linarith
  rw [complexGeneratingParameter,pow_two,← Complex.exp_add]
  rw [show Complex.log (1+q)/2+Complex.log (1+q)/2 = Complex.log (1+q) by ring,
    Complex.exp_log hn]

theorem complexGeneratingParameter_ofReal {q : ℝ} (hq : -1 < q) :
    complexGeneratingParameter (q:ℂ) = (Real.exp (Real.log (1+q)/2):ℂ) := by
  simp only [complexGeneratingParameter,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_log (show 0 ≤ 1+q by linarith),Complex.ofReal_add,Complex.ofReal_one]

theorem complexGeneratingParameter_zero : complexGeneratingParameter 0 = 1 := by
  simp [complexGeneratingParameter]

theorem differentiableOn_complexGeneratingParameter :
    DifferentiableOn ℂ complexGeneratingParameter {q | -1 < q.re} := by
  intro q hq
  have hpos : 0 < (1+q).re := by
    change -1 < q.re at hq
    simp only [Complex.add_re,Complex.one_re]
    linarith
  have hlog := Complex.differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hpos))
  have hlin : DifferentiableAt ℂ (fun w : ℂ => 1+w) q := by fun_prop
  have h := (hlog.comp q hlin).div_const 2
  exact ((Complex.differentiableAt_exp.comp q h).differentiableWithinAt)

theorem norm_complexGeneratingParameter_le {q : ℂ} (hq : -1 < q.re) {M : ℝ}
    (hM : 0 ≤ M) (h : ‖q‖ ≤ M) :
    ‖complexGeneratingParameter q‖ ≤ 1+M := by
  have hsq : ‖complexGeneratingParameter q‖^2 ≤ 1+M := by
    rw [← norm_pow,complexGeneratingParameter_sq hq]
    exact (norm_add_le _ _).trans (by simpa only [norm_one] using add_le_add le_rfl h)
  have h1 : 1 ≤ 1+M := by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans h1)).mp
  exact hsq.trans (by nlinarith [sq_nonneg M])

end KacLimitSet2611
