import KacLimitSet2611.GaussianFinFourierKernel
import KacLimitSet2611.ChernoffUpper

/-! Gaussian smoothing bounds a ball probability by the Gaussian
average of the modulus of the characteristic function. -/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def finFourierProbe {d : ℕ} (t x : Fin d → ℝ) : ℂ :=
  Complex.exp (((∑ j : Fin d,t j*x j):ℝ)*Complex.I)

theorem norm_finFourierProbe {d : ℕ} (t x : Fin d → ℝ) : ‖finFourierProbe t x‖=1 := by
  simp [finFourierProbe,Complex.norm_exp,Complex.mul_re]

theorem measurable_finFourierProbe {d : ℕ} :
    Measurable (Function.uncurry (finFourierProbe (d:=d))) := by
  unfold Function.uncurry finFourierProbe
  fun_prop

theorem finFourierProbe_add {d : ℕ} (t x y : Fin d → ℝ) :
    finFourierProbe t (x+y)=finFourierProbe t x*finFourierProbe t y := by
  simp only [finFourierProbe,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,add_mul,
    Complex.exp_add]

noncomputable def finFourierTransform {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Ω → Fin d → ℝ) (t : Fin d → ℝ) : ℂ :=
  ∫ x, finFourierProbe t (X x) ∂μ

theorem measurable_finFourierTransform {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X) :
    Measurable (finFourierTransform μ X) := by
  exact ((measurable_finFourierProbe.comp
    (measurable_fst.prodMk (hX.comp measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

theorem norm_finFourierTransform_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Fin d → ℝ) (t : Fin d → ℝ) :
    ‖finFourierTransform μ X t‖≤1 := by
  unfold finFourierTransform
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_finFourierProbe,integral_const,probReal_univ,one_smul]

set_option maxHeartbeats 1200000 in
theorem integral_finFourierTransform_standardGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {X : Ω → Fin d → ℝ} (hX : Measurable X) :
    (∫ t, finFourierTransform μ X t ∂standardGaussianFinProduct d) =
      Complex.ofReal (∫ x, Real.exp (-(∑ j : Fin d,(X x j)^2)/2) ∂μ) := by
  let γ := standardGaussianFinProduct d
  have hI : Integrable (Function.uncurry (fun t (x : Ω) => finFourierProbe t (X x)))
      (γ.prod μ) := by
    have hm : Measurable (Function.uncurry (fun t (x : Ω) => finFourierProbe t (X x))) :=
      (measurable_finFourierProbe (d:=d)).comp
        (show Measurable (fun p : (Fin d → ℝ) × Ω => (p.1,X p.2)) from
          measurable_fst.prodMk (hX.comp measurable_snd))
    have hOne : Integrable (fun _ : (Fin d → ℝ) × Ω => (1:ℝ)) (γ.prod μ) :=
      integrable_const 1
    refine hOne.mono' hm.aestronglyMeasurable (ae_of_all _ (fun p => ?_))
    change ‖finFourierProbe p.1 (X p.2)‖≤1
    rw [norm_finFourierProbe]
  unfold finFourierTransform
  rw [integral_integral_swap hI]
  calc
    _ = ∫ x, Complex.ofReal (Real.exp (-(∑ j : Fin d,(X x j)^2)/2)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simpa only [finFourierProbe,mul_comm] using integral_standardGaussianFin_exp_dot (X x)
    _ = _ := integral_ofReal

theorem norm_finFourierTransform_sub_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Ω → Fin d → ℝ) (a t : Fin d → ℝ) :
    ‖finFourierTransform μ (fun x => X x-a) t‖=‖finFourierTransform μ X t‖ := by
  have h (x : Ω) : finFourierProbe t (X x-a)=finFourierProbe t (-a)*finFourierProbe t (X x) := by
    rw [sub_eq_neg_add,finFourierProbe_add]
  unfold finFourierTransform
  simp_rw [h]
  have he := integral_const_mul (μ:=μ) (finFourierProbe t (-a)) (fun x : Ω => finFourierProbe t (X x))
  calc
    _ = ‖finFourierProbe t (-a)*(∫ x, finFourierProbe t (X x) ∂μ)‖ := congrArg norm he
    _ = _ := by rw [norm_mul,norm_finFourierProbe,one_mul]

theorem measureReal_fin_ball_le_gaussian_smoothing
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : Ω → Fin d → ℝ} (hX : Measurable X) (a : Fin d → ℝ) :
    μ.real {x | (∑ j : Fin d,(X x j-a j)^2)≤1} ≤
      Real.exp (1/2) * ∫ t, ‖finFourierTransform μ X t‖ ∂standardGaussianFinProduct d := by
  let Y (x : Ω) := X x-a
  let F (x : Ω) := Real.exp (-(∑ j : Fin d,(Y x j)^2)/2)
  have hY : Measurable Y := hX.sub measurable_const
  have hf : Measurable F := by unfold F; fun_prop
  have hf₀ (x : Ω) : 0≤F x := (Real.exp_pos _).le
  have hf₁ (x : Ω) : F x≤1 := by
    unfold F
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg (fun j _ => sq_nonneg _))) (by norm_num))
  have hIf : Integrable F μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hf₀ x)]; exact hf₁ x))
  have he : (∫ x,F x ∂μ) ≤ ∫ t, ‖finFourierTransform μ X t‖ ∂standardGaussianFinProduct d := by
    have hh := integral_finFourierTransform_standardGaussian (μ:=μ) hY
    change _ = Complex.ofReal (∫ x,F x ∂μ) at hh
    have hs : ‖Complex.ofReal (∫ x,F x ∂μ)‖=∫ x,F x ∂μ := by
      exact (Complex.norm_real _).trans (abs_of_nonneg (integral_nonneg hf₀))
    rw [←hs,←hh]
    simpa only [Y,norm_finFourierTransform_sub_const] using
      norm_integral_le_integral_norm (finFourierTransform μ Y)
  have hsub : {x | (∑ j : Fin d,(X x j-a j)^2)≤1} ⊆ {x | Real.exp (-(1/2:ℝ))≤F x} := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have h : (∑ j : Fin d,(Y x j)^2)≤1 := hx
    linarith only [h]
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf₀) hIf (Real.exp (-(1/2:ℝ)))
  have hbound := ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans h).trans he
  have hh := (le_div_iff₀' (Real.exp_pos _)).mpr hbound
  simpa only [Real.exp_neg,div_inv_eq_mul,mul_comm (Real.exp (1/2))] using hh

end KacLimitSet2611
