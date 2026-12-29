import KacLimitSet2611.GaussianDerivCovariance

/-! Mean-square secants converge to the path derivative, even as their base sites move. -/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

theorem gaussianSechDerivL2_norm (u : ℝ) : ‖gaussianSechDerivL2 u‖ = 1 := by
  have h : ‖gaussianSechDerivL2 u‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, gaussianSechDerivL2_inner]
    simp
  nlinarith [norm_nonneg (gaussianSechDerivL2 u)]

theorem continuous_gaussianSechDerivL2 : Continuous gaussianSechDerivL2 := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let s := fun v : ℝ => (Real.cosh (v-u))⁻¹
  let t := fun v : ℝ => Real.tanh (v-u)
  have hs : Continuous s := (Real.continuous_cosh.comp (continuous_id.sub continuous_const)).inv₀
    (fun v => (Real.cosh_pos (v-u)).ne')
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = (fun v => Real.sinh v / Real.cosh v) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun v => (Real.cosh_pos v).ne')
  have ht : Continuous t := htanh.comp (continuous_id.sub continuous_const)
  have hc : Continuous (fun v => 2 - 2*((s v)^2-(t v)^2)*(s v)) := by fun_prop
  have he (v : ℝ) : ‖gaussianSechDerivL2 v - gaussianSechDerivL2 u‖^2 =
      2 - 2*((s v)^2-(t v)^2)*(s v) := by
    rw [norm_sub_sq_real, gaussianSechDerivL2_norm, gaussianSechDerivL2_norm, gaussianSechDerivL2_inner]
    dsimp [s,t]
    ring
  have hsq : Tendsto (fun v => ‖gaussianSechDerivL2 v - gaussianSechDerivL2 u‖^2) (𝓝 u) (𝓝 0) := by
    simp_rw [he]
    convert hc.continuousAt.tendsto (x := u) using 1
    simp [s,t]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

theorem tendsto_moving_secant_of_hasStrictDerivAt {E α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α} {F : ℝ → E} {D : E} {u : ℝ} {v h : α → ℝ}
    (hd : HasStrictDerivAt F D u) (hv : Tendsto v l (𝓝 u)) (hh : Tendsto h l (𝓝 0))
    (hne : ∀ᶠ t in l, h t ≠ 0) :
    Tendsto (fun t => (h t)⁻¹ • (F (v t+h t) - F (v t))) l (𝓝 D) := by
  have hpair : Tendsto (fun t => (v t+h t, v t)) l (𝓝 (u,u)) := by
    apply Tendsto.prodMk_nhds _ hv
    simpa only [add_zero] using hv.add hh
  have hlittle := (hasDerivAtFilter_iff_isLittleO.mp hd).comp_tendsto hpair
  have hlittle' : (fun t => F (v t+h t) - F (v t) - h t • D) =o[l] h := by
    simpa only [Function.comp_def, add_sub_cancel_left] using hlittle
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le (norm_nonneg _)), ?_⟩
  intro a ha
  filter_upwards [Asymptotics.isLittleO_iff.mp hlittle' (half_pos ha), hne] with t ht htne
  have he : F (v t+h t) - F (v t) - h t • D =
      h t • ((h t)⁻¹ • (F (v t+h t) - F (v t)) - D) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ htne, one_smul]
  rw [he, norm_smul, mul_comm (a/2)] at ht
  exact ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr htne)).mp ht).trans_lt (half_lt_self ha)

noncomputable def gaussianSecantL2 (u h : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  h⁻¹ • (gaussianSechL2 (u+h) - gaussianSechL2 u)

noncomputable def gaussianSecant (u h : ℝ) (ω : ℕ → ℝ) : ℝ :=
  h⁻¹ * (gaussianRegularProcess (u+h) ω - gaussianRegularProcess u ω)

theorem tendsto_gaussianSecantL2 {α : Type*} {l : Filter α} {u : ℝ} {v h : α → ℝ}
    (hv : Tendsto v l (𝓝 u)) (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ t in l, h t ≠ 0) :
    Tendsto (fun t => gaussianSecantL2 (v t) (h t)) l (𝓝 (gaussianSechDerivL2 u)) :=
  tendsto_moving_secant_of_hasStrictDerivAt
    (hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall hasDerivAt_gaussianSechL2) continuous_gaussianSechDerivL2.continuousAt)
    hv hh hne

theorem gaussianSecantL2_ae (u h : ℝ) :
    gaussianSecantL2 u h =ᵐ[gaussianCoefficientMeasure] gaussianSecant u h := by
  filter_upwards [Lp.coeFn_smul (h⁻¹ : ℝ) (gaussianSechL2 (u+h)-gaussianSechL2 u),
    Lp.coeFn_sub (gaussianSechL2 (u+h)) (gaussianSechL2 u),
    gaussianSechL2_ae_regular (u+h), gaussianSechL2_ae_regular u] with ω hmul hsub h₁ h₂
  simp only [gaussianSecantL2, gaussianSecant, hmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, h₁, h₂]

theorem gaussianSecant_mean (u h : ℝ) :
    (∫ ω, gaussianSecant u h ω ∂gaussianCoefficientMeasure) = 0 := by
  have hm (v : ℝ) : (∫ ω, gaussianRegularProcess v ω ∂gaussianCoefficientMeasure) = 0 :=
    (integral_congr_ae (gaussianSechL2_ae_regular v)).symm.trans (gaussianSechProcess_mean v)
  have hi (v : ℝ) : Integrable (gaussianRegularProcess v) gaussianCoefficientMeasure :=
    ((gaussianRegularProcess_standardLaw v).hasGaussianLaw).integrable
  simp only [gaussianSecant, integral_const_mul, integral_sub (hi (u+h)) (hi u), hm, sub_self, mul_zero]

end KacLimitSet2611
