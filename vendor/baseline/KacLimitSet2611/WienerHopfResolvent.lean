import KacLimitSet2611.WienerHopfL2

/-! A real resolvent for the genuine Wiener--Hopf operator. For every q > -1,
I + q T_L is invertible, with a bound independent of the interval length.
This does not assert a complex holomorphic extension or a Fredholm identity. -/

open MeasureTheory

namespace KacLimitSet2611

noncomputable def whShiftedForm (L q : ℝ) :
    Lp ℝ 2 (whWindowMeasure L) →L[ℝ] Lp ℝ 2 (whWindowMeasure L) →L[ℝ] ℝ :=
  (show Lp ℝ 2 (whWindowMeasure L) →L[ℝ] Lp ℝ 2 (whWindowMeasure L) →L[ℝ] ℝ
    from innerSL ℝ) + q • whL2Bilinear L

theorem whShiftedForm_apply (L q : ℝ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    whShiftedForm L q f g = inner ℝ f g + q * whBilinear (whWindowMeasure L) f g := rfl

theorem whShiftedForm_lower (L q : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    min 1 (1+q)*‖f‖^2 ≤ whShiftedForm L q f f := by
  rw [whShiftedForm_apply, real_inner_self_eq_norm_sq]
  obtain ⟨h0,h1⟩ := whWindow_quadratic_bounds L (Lp.memLp f)
  rw [integral_sq_L2] at h1
  by_cases hq : 0 ≤ q
  · rw [min_eq_left (by linarith : (1:ℝ) ≤ 1+q)]
    nlinarith [mul_nonneg hq h0]
  · rw [min_eq_right (by linarith : 1+q ≤ (1:ℝ))]
    have hm := mul_le_mul_of_nonpos_left h1 (le_of_not_ge hq)
    nlinarith

theorem whShiftedForm_coercive (L q : ℝ) (hq : -1 < q) :
    IsCoercive (whShiftedForm L q) := by
  refine ⟨min 1 (1+q), lt_min (by norm_num) (by linarith), ?_⟩
  intro f
  simpa only [pow_two, mul_assoc] using whShiftedForm_lower L q f

noncomputable def whResolventEquiv (L q : ℝ) (hq : -1 < q) :
    Lp ℝ 2 (whWindowMeasure L) ≃L[ℝ] Lp ℝ 2 (whWindowMeasure L) :=
  (whShiftedForm_coercive L q hq).continuousLinearEquivOfBilin

theorem whResolventEquiv_apply (L q : ℝ) (hq : -1 < q)
    (f : Lp ℝ 2 (whWindowMeasure L)) :
    whResolventEquiv L q hq f = f + q • whOperator L f := by
  apply ext_inner_right ℝ
  intro g
  change inner ℝ ((whShiftedForm_coercive L q hq).continuousLinearEquivOfBilin f) g = _
  rw [IsCoercive.continuousLinearEquivOfBilin_apply, whShiftedForm_apply,
    inner_add_left, real_inner_smul_left, whOperator_inner]

/-- The inverse exists for all real q > -1, not just a small Neumann-series range. -/
noncomputable def whResolvent (L q : ℝ) (hq : -1 < q) :
    Lp ℝ 2 (whWindowMeasure L) →L[ℝ] Lp ℝ 2 (whWindowMeasure L) :=
  (whResolventEquiv L q hq).symm.toContinuousLinearMap

theorem whResolvent_solve (L q : ℝ) (hq : -1 < q)
    (f : Lp ℝ 2 (whWindowMeasure L)) :
    whResolvent L q hq f + q • whOperator L (whResolvent L q hq f) = f := by
  rw [← whResolventEquiv_apply L q hq]
  exact (whResolventEquiv L q hq).apply_symm_apply f

theorem whResolvent_left_inverse (L q : ℝ) (hq : -1 < q)
    (f : Lp ℝ 2 (whWindowMeasure L)) :
    whResolvent L q hq (f + q • whOperator L f) = f := by
  rw [← whResolventEquiv_apply L q hq]
  exact (whResolventEquiv L q hq).symm_apply_apply f

theorem whShiftedOperator_norm_lower (L q : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    min 1 (1+q)*‖f‖ ≤ ‖f+q • whOperator L f‖ := by
  have hb := whShiftedForm_lower L q f
  have hi := real_inner_le_norm (f+q • whOperator L f) f
  rw [inner_add_left, real_inner_smul_left, whOperator_inner,
    real_inner_self_eq_norm_sq] at hi
  rw [whShiftedForm_apply, real_inner_self_eq_norm_sq] at hb
  by_cases hf : f = 0
  · simp [hf]
  · have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    nlinarith

theorem whResolvent_norm_apply_le (L q : ℝ) (hq : -1 < q)
    (f : Lp ℝ 2 (whWindowMeasure L)) :
    ‖whResolvent L q hq f‖ ≤ (min 1 (1+q))⁻¹ * ‖f‖ := by
  have hb := whShiftedOperator_norm_lower L q (whResolvent L q hq f)
  rw [whResolvent_solve] at hb
  have hm : 0 < min 1 (1+q) := lt_min (by norm_num) (by linarith)
  exact (le_inv_mul_iff₀ hm).mpr hb

theorem whResolvent_norm_le (L q : ℝ) (hq : -1 < q) :
    ‖whResolvent L q hq‖ ≤ (min 1 (1+q))⁻¹ := by
  have hm : 0 < min 1 (1+q) := lt_min (by norm_num) (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hm).le
  exact whResolvent_norm_apply_le L q hq

theorem whResolvent_positive_tilt_bound (L θ : ℝ) (hθ : 0 ≤ θ) :
    ‖whResolvent L (Real.exp (2*θ)-1) (by linarith [Real.exp_pos (2*θ)])‖ ≤ 1 := by
  have hq : 0 ≤ Real.exp (2*θ)-1 := by
    have he := Real.one_le_exp (show 0 ≤ 2*θ by positivity)
    linarith
  simpa only [min_eq_left (show (1:ℝ) ≤ 1+(Real.exp (2*θ)-1) by linarith), inv_one]
    using whResolvent_norm_le L (Real.exp (2*θ)-1) (by linarith [Real.exp_pos (2*θ)])

end KacLimitSet2611
