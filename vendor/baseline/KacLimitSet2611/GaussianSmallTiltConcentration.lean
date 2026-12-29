import KacLimitSet2611.GaussianPositivePressure
import KacLimitSet2611.PressureNormalization

/-! The complex boundary estimate gives a finite-volume upper pressure
on both sides of zero. The derivative at zero then gives both tails. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem gaussianZeroCount_eventually_cgf_upper_of_small_tilt (θ : ℝ)
    (hθ : -(1/4:ℝ)<Real.exp (2*θ)-1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop, cgf (gaussianZeroCount L) gaussianCoefficientMeasure θ/L
      < kacPressure θ+ε := by
  let q := Real.exp (2*θ)-1
  let C := max 1 (complexEndpointConstant (2+|q|))
  have hq : -1<q := by linarith only [hθ]
  have hs : Real.log (1+q)/2=θ := by
    rw [show 1+q=Real.exp (2*θ) by unfold q; ring,Real.log_exp]
    ring
  refine gaussianZeroCount_eventually_cgf_upper_of_polynomial_envelope θ C
    (zero_lt_one.trans_le (le_max_left _ _)) 4 ?_ ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hV := whFredholmKernelSeries_tilt_pos L θ hL.le
  have h := norm_gaussianComplexBoundaryRatio_le hL |q| (abs_nonneg q)
    (q:=(q:ℂ)) (by simpa only [Complex.ofReal_re] using hθ)
    (by rw [Complex.norm_real,Real.norm_eq_abs])
  rw [gaussianComplexBoundaryRatio_ofReal L hq,hs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) hV.le)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) _) (by positivity))
  simpa only [mul_comm (whFredholmKernelSeries L (Real.exp (2*θ)-1))] using (div_le_iff₀ hV).mp h'

private theorem exists_small_tilts_with_pressure_gap {ε : ℝ} (hε : 0<ε) :
    ∃ s t : ℝ, 0<s ∧ 0<t ∧ -(1/4:ℝ)<Real.exp (2*(-t))-1 ∧
      kacPressure s<s*(1/Real.pi+ε/2) ∧
      kacPressure (-t)<(-t)*(1/Real.pi-ε/2) := by
  have hc : HasDerivAt kacPressure (1/Real.pi) 0 := by
    have h := hasDerivAt_kacPressure (show (0:ℝ)≤0 by rfl)
    rw [←deriv_kacPressure (show (0:ℝ)≤0 by rfl),deriv_kacPressure_zero_eq] at h
    exact h
  have hR : Tendsto (fun s => kacPressure s/s) (𝓝[>] (0:ℝ)) (𝓝 (1/Real.pi)) := by
    simpa only [slope_fun_def_field,kacPressure_zero,sub_zero] using
      hc.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hL : Tendsto (fun s => kacPressure s/s) (𝓝[<] (0:ℝ)) (𝓝 (1/Real.pi)) := by
    simpa only [slope_fun_def_field,kacPressure_zero,sub_zero] using
      hc.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
  have hPos : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s∈Ioi 0 := self_mem_nhdsWithin
  have hNeg : ∀ᶠ v : ℝ in 𝓝[<] (0:ℝ), v∈Iio 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,hs'⟩ := (hPos.and
    (hR.eventually (eventually_lt_nhds (show 1/Real.pi<1/Real.pi+ε/2 by linarith)))).exists
  have hQ : ∀ᶠ s : ℝ in 𝓝[<] (0:ℝ), -(1/4:ℝ)<Real.exp (2*s)-1 := by
    have hcont : Continuous (fun s : ℝ => Real.exp (2*s)-1) := by fun_prop
    have ht := hcont.continuousAt (x:=(0:ℝ))
    change Tendsto _ _ (𝓝 (Real.exp (2*0)-1)) at ht
    simp only [mul_zero,Real.exp_zero,sub_self] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds (by norm_num))
  obtain ⟨v,hv,hv',hvQ⟩ := (hNeg.and
    ((hL.eventually (eventually_gt_nhds (show 1/Real.pi-ε/2<1/Real.pi by linarith))).and hQ)).exists
  refine ⟨s,-v,hs,neg_pos.mpr hv,by simpa only [neg_neg] using hvQ,?_ ,?_⟩
  · simpa only [mul_comm s] using (div_lt_iff₀ hs).mp hs'
  · rw [neg_neg]
    simpa only [mul_comm v] using (lt_div_iff_of_neg hv).mp hv'

theorem gaussianZeroCount_exponential_deviation {ε : ℝ} (hε : 0<ε) :
    ∃ γ>0, ∀ᶠ L : ℝ in atTop,
      gaussianCoefficientMeasure.real {ω | ε ≤ |gaussianZeroCount L ω/L-1/Real.pi|} ≤
        2*Real.exp (-γ*L) := by
  obtain ⟨s,t,hs,ht,htQ,hps,hpt⟩ := exists_small_tilts_with_pressure_gap hε
  let γ := min s t*ε/4
  have hγ : 0<γ := div_pos (mul_pos (lt_min hs ht) hε) (by norm_num)
  have hγs : γ ≤ s*ε/4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le) (by norm_num)
  have hγt : γ ≤ t*ε/4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le) (by norm_num)
  refine ⟨γ,hγ,?_⟩
  have hup := gaussianZeroCount_eventually_cgf_upper_of_small_tilt s
    (by have h := Real.one_lt_exp_iff.mpr (show 0<2*s by positivity); linarith)
    (ε:=s*ε/4) (by positivity)
  have hdn := gaussianZeroCount_eventually_cgf_upper_of_small_tilt (-t) htQ
    (ε:=t*ε/4) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),hup,hdn] with L hL hU hD
  let μ := gaussianCoefficientMeasure
  let X := gaussianZeroCount L
  let a := (1/Real.pi+ε)*L
  let b := (1/Real.pi-ε)*L
  let A := {ω | a≤X ω}
  let B := {ω | -b≤(-X) ω}
  have hsub : {ω | ε≤|X ω/L-1/Real.pi|} ⊆ A∪B := by
    intro ω h
    change ε≤|X ω/L-1/Real.pi| at h
    rcases le_abs.mp h with h | h
    · left
      change (1/Real.pi+ε)*L≤X ω
      exact (le_div_iff₀ hL).mp (by linarith only [h])
    · right
      change -b≤ -X ω
      have h' : X ω/L≤1/Real.pi-ε := by linarith only [h]
      exact neg_le_neg ((div_le_iff₀ hL).mp h')
  have hA : μ.real A≤Real.exp (-γ*L) := by
    refine (measure_ge_le_exp_cgf a hs.le (integrable_exp_gaussianZeroCount L s)).trans ?_
    apply Real.exp_le_exp.mpr
    have h := (div_lt_iff₀ hL).mp hU
    change -s*((1/Real.pi+ε)*L)+cgf X μ s≤_
    nlinarith only [h,mul_lt_mul_of_pos_right hps hL,mul_le_mul_of_nonneg_right hγs hL.le]
  have hB : μ.real B≤Real.exp (-γ*L) := by
    have hi : Integrable (fun ω => Real.exp (t*(-X) ω)) μ := by
      simpa only [Pi.neg_apply,mul_neg,neg_mul] using integrable_exp_gaussianZeroCount L (-t)
    refine (measure_ge_le_exp_cgf (-b) ht.le hi).trans ?_
    apply Real.exp_le_exp.mpr
    rw [cgf_neg]
    have h := (div_lt_iff₀ hL).mp hD
    change -t*(-((1/Real.pi-ε)*L))+cgf X μ (-t)≤_
    nlinarith only [h,mul_lt_mul_of_pos_right hpt hL,mul_le_mul_of_nonneg_right hγt hL.le]
  exact (measureReal_mono hsub).trans ((measureReal_union_le A B).trans (by
    linarith only [hA,hB]))

end KacLimitSet2611
