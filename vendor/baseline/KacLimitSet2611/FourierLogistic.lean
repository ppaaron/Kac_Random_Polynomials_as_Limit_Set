import Mathlib

/-! A global sigmoid substitution for the complex Beta integral.
The real positive bases keep every complex power on the principal branch. -/

open MeasureTheory Set Complex

namespace KacLimitSet2611

theorem cpow_real_exp (x : ℝ) (s : ℂ) :
    (Real.exp x : ℂ)^s = Complex.exp ((x : ℂ)*s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne')]
  rw [← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]

theorem sigmoid_beta_weight (s : ℂ) (x : ℝ) :
    ((Real.sigmoid x * (1-Real.sigmoid x) : ℝ) : ℂ) *
      ((Real.sigmoid x : ℂ)^(s-1) * (1-(Real.sigmoid x : ℂ))^((1-s)-1)) =
      Complex.exp ((x : ℂ)*s)/(1+Complex.exp (x : ℂ)) := by
  have ha : (Real.sigmoid x : ℂ) ≠ 0 := by exact_mod_cast (Real.sigmoid_pos x).ne'
  have hb : (Real.sigmoid (-x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sigmoid_pos (-x)).ne'
  have hb' : 1-(Real.sigmoid x : ℂ) = (Real.sigmoid (-x) : ℂ) := by
    rw [Real.sigmoid_neg]
    push_cast
    rfl
  have hab : (Real.sigmoid x : ℂ) = (Real.sigmoid (-x) : ℂ)*(Real.exp x : ℂ) := by
    have hh := Real.sigmoid_mul_rexp_neg (-x)
    simp only [neg_neg] at hh
    exact_mod_cast hh.symm
  push_cast
  rw [hb']
  calc
    _ = (Real.sigmoid x : ℂ)^s * (Real.sigmoid (-x) : ℂ)^(1-s) := by
      have hA := Complex.cpow_add 1 (s-1) ha
      have hB := Complex.cpow_add 1 ((1-s)-1) hb
      simp only [Complex.cpow_one] at hA hB
      calc
        _ = ((Real.sigmoid x : ℂ)*(Real.sigmoid x : ℂ)^(s-1)) *
            ((Real.sigmoid (-x) : ℂ)*(Real.sigmoid (-x) : ℂ)^((1-s)-1)) := by ring
        _ = _ := by rw [← hA, ← hB]; congr 1 <;> congr 1 <;> ring
    _ = ((Real.sigmoid (-x) : ℂ)^s * (Real.exp x : ℂ)^s) *
        (Real.sigmoid (-x) : ℂ)^(1-s) := by
      rw [hab, Complex.mul_cpow_ofReal_nonneg (Real.sigmoid_nonneg (-x)) (Real.exp_pos x).le]
    _ = (Real.sigmoid (-x) : ℂ) * Complex.exp ((x : ℂ)*s) := by
      rw [cpow_real_exp]
      have hh := Complex.cpow_add s (1-s) hb
      simp only [add_sub_cancel, Complex.cpow_one] at hh
      rw [mul_right_comm, ← hh]
    _ = _ := by
      simp only [Real.sigmoid_def, neg_neg, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_exp]
      ring

theorem integral_sigmoid_substitution (g : ℝ → ℂ) :
    (∫ t in Ioo (0 : ℝ) 1, g t) =
      ∫ x : ℝ, (Real.sigmoid x*(1-Real.sigmoid x)) • g (Real.sigmoid x) := by
  have hh := integral_image_eq_integral_abs_deriv_smul (f := Real.sigmoid)
    (f' := fun x => Real.sigmoid x*(1-Real.sigmoid x)) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    Real.sigmoid_injective.injOn g
  simpa only [image_univ, Real.range_sigmoid, Measure.restrict_univ,
    abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))] using hh

theorem betaIntegral_eq_logistic_integral (s : ℂ) :
    Complex.betaIntegral s (1-s) =
      ∫ x : ℝ, Complex.exp ((x : ℂ)*s)/(1+Complex.exp (x : ℂ)) := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_sigmoid_substitution]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simpa only [Complex.real_smul] using sigmoid_beta_weight s x)

theorem logistic_integral_eq_pi_div_sin (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (∫ x : ℝ, Complex.exp ((x : ℂ)*s)/(1+Complex.exp (x : ℂ))) =
      (Real.pi : ℂ)/Complex.sin ((Real.pi : ℂ)*s) := by
  rw [← betaIntegral_eq_logistic_integral,
    Complex.betaIntegral_eq_Gamma_mul_div s (1-s) hs0 (by simp only [sub_re, one_re]; linarith),
    add_sub_cancel, Complex.Gamma_one, div_one, Complex.Gamma_mul_Gamma_one_sub]

end KacLimitSet2611
