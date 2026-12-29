import KacChapterSeven.VariableCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem expI_cubic (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - (1 + y * Complex.I - (y:ℂ)^2/2)‖ ≤ 4*|y|^3 := by
  by_cases h : |y| ≤ 1
  · have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp (y * Complex.I) 3
    rw [show (∑ m ∈ Finset.range 3, (y * Complex.I)^m / (m.factorial:ℂ)) =
      1 + y * Complex.I - (y:ℂ)^2/2 by
        norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at ht
    exact ht.trans (by rw [mul_comm]; gcongr; linarith [Real.exp_le_exp.mpr h, Real.exp_one_lt_d9])
  · have hb : 1 ≤ |y| := le_of_not_ge h
    have h₂ := pow_le_pow_right₀ hb (show 1 ≤ 2 by decide)
    have h₃ := pow_le_pow_right₀ hb (show 2 ≤ 3 by decide)
    rw [pow_one] at h₂
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]
    apply le_trans (add_le_add_right (norm_sub_le _ _) _)
    apply le_trans (add_le_add_right (add_le_add_left (norm_add_le _ _) _) _)
    norm_num [norm_mul,norm_div,norm_pow]
    linarith [sq_abs y]

theorem int_charTaylor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hx : Measurable X) (h₂ : MemLp X 2 P)
    (hm : (∫ x, X x ∂P) = 0) (hs : (∫ x, X x ^ 2 ∂P) = 1)
    (hi : Integrable (fun x => |X x|^3) P) (t : ℝ) :
    ‖charFun (P.map X) t - (1 - (t:ℂ)^2/2)‖ ≤ 4*|t|^3 * ∫ x, |X x|^3 ∂P := by
  let g (x : Ω) := Complex.exp ((t:ℂ) * X x * Complex.I)
  let f (x : Ω) := 1 + ((t:ℂ)*Complex.I) * X x - ((t:ℂ)^2/2) * (↑(X x ^ 2) : ℂ)
  have hg : Integrable g P := (integrable_const (1:ℝ)).mono'
    (by unfold g; fun_prop) (Eventually.of_forall (fun x => by
      simp only [g,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,le_refl]))
  have h₁ := ((h₂.integrable (by norm_num)).ofReal).const_mul ((t:ℂ)*Complex.I)
  have h₃ := h₂.integrable_sq.ofReal.const_mul ((t:ℂ)^2/2)
  have hf : Integrable f P := ((integrable_const _).add h₁).sub h₃
  have he : (∫ x, f x ∂P) = 1 - (t:ℂ)^2/2 := by
    unfold f
    erw [integral_sub (show Integrable (fun x => 1 + ((t:ℂ)*Complex.I) * X x) P from (integrable_const _).add h₁) h₃, integral_add (integrable_const _) h₁,
      integral_const,integral_const_mul,integral_const_mul,integral_complex_ofReal,
      integral_complex_ofReal,hm,hs]
    simp
  rw [charFun_apply_real,integral_map hx.aemeasurable (by fun_prop), ← he,
    ← integral_sub hg hf, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with x
  have hu := expI_cubic (t*X x)
  rw [abs_mul,mul_pow,← mul_assoc,Complex.ofReal_mul] at hu
  convert hu using 2
  unfold g f
  push_cast
  ring

end KacChapterSeven
