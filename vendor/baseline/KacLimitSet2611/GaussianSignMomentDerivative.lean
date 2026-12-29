import KacLimitSet2611.GaussianOneSiteRegression
import KacLimitSet2611.GaussianSignAverage
import KacLimitSet2611.GaussianWeightedContinuity
import KacLimitSet2611.GaussianZeroIntervals

/-! Exact displacement and the derivative of a sign moment in one observation time. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι]

noncomputable def gaussianSignMomentWithLead (t : ℝ) (v : ι → ℝ) : ℝ :=
  ∫ ω, Real.sign (gaussianRegularProcess t ω) *
    ∏ i, Real.sign (gaussianRegularProcess (v i) ω) ∂gaussianCoefficientMeasure

theorem gaussianSignMomentWithLead_sub_eq_average (a h : ℝ) (v : ι → ℝ) :
    gaussianSignMomentWithLead (a+h) v - gaussianSignMomentWithLead a v =
      (2*Real.sinh h) * ∫ ω, gaussianRegularProcess (a+h) ω *
        gaussianSignAverage (Real.sinh h * gaussianRegularProcess (a+h) ω)
          (fun i => Real.sinh (v i-a) * gaussianRegularProcess (v i) ω) ∂gaussianCoefficientMeasure := by
  let P := (gaussianReal 0 1).prod gaussianCoefficientMeasure
  let V (ω : ℕ → ℝ) (i : ι) := Real.sinh (v i-a) * gaussianRegularProcess (v i) ω
  let I (t : ℝ) (p : ℝ × (ℕ → ℝ)) :=
    Real.sign (p.1 + Real.sinh (t-a)*gaussianRegularProcess t p.2) *
      ∏ i, Real.sign (p.1 + V p.2 i)
  have hI (t : ℝ) : Integrable (I t) P := by
    have hm : Measurable (I t) :=
      (measurable_realSign.comp (measurable_fst.add
        (measurable_const.mul ((measurable_gaussianRegularProcess t).comp measurable_snd)))).mul
        (Finset.measurable_prod _ (fun i _ => measurable_realSign.comp (measurable_fst.add
          (measurable_const.mul ((measurable_gaussianRegularProcess (v i)).comp measurable_snd)))))
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with p
    dsimp only [I]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (abs_realSign_le_one _) (abs_nonneg _) (abs_prod_realSign_le_one _ _)
  have he (t : ℝ) : gaussianSignMomentWithLead t v = ∫ p, I t p ∂P := by
    let F (f : ℝ → ℝ) := Real.sign (f t) * ∏ i, Real.sign (f (v i))
    have hm : Measurable F := (measurable_realSign.comp (measurable_pi_apply t)).mul
      (Finset.measurable_prod _ (fun i _ => measurable_realSign.comp (measurable_pi_apply (v i))))
    change (∫ ω, F (fun u => gaussianRegularProcess u ω) ∂gaussianCoefficientMeasure) = _
    rw [integral_gaussianPath_eq_oneSite_reconstruction a hm]
    apply integral_congr_ae
    filter_upwards with p
    have hs (u : ℝ) : Real.sign (gaussianOneSiteReconstruction a p u) =
        Real.sign (p.1 + Real.sinh (u-a)*gaussianRegularProcess u p.2) := by
      have hp : 0 < sechCovariance u a := inv_pos.mpr (Real.cosh_pos _)
      rw [gaussianOneSiteReconstruction_eq_sech_mul, realSign_mul_of_pos hp]
    simp only [F, I, V, hs]
  let D (p : ℝ × (ℕ → ℝ)) := (Real.sign (p.1 + Real.sinh h * gaussianRegularProcess (a+h) p.2) -
      Real.sign p.1) * ∏ i, Real.sign (p.1 + V p.2 i)
  have hD : I (a+h) - I a = D := by
    funext p
    simp only [I, D, Pi.sub_apply, add_sub_cancel_left, sub_self, Real.sinh_zero, zero_mul,
      add_zero, sub_mul]
  rw [he (a+h), he a, ← integral_sub (hI (a+h)) (hI a)]
  change (∫ p, (I (a+h)-I a) p ∂P) = _
  rw [hD]
  have hiD : Integrable D P := hD ▸ (hI (a+h)).sub (hI a)
  rw [show P = (gaussianReal 0 1).prod gaussianCoefficientMeasure from rfl, integral_prod_symm D hiD,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [D, integral_standardGaussian_sign_sub_mul_prod, V]
  ring

set_option maxHeartbeats 600000 in
theorem hasDerivAt_gaussianSignMomentWithLead (a : ℝ) (v : ι → ℝ) (hv : ∀ i, v i ≠ a) :
    HasDerivAt (fun t => gaussianSignMomentWithLead t v)
      (2 * ∫ ω, gaussianRegularProcess a ω *
        (gaussianPDFReal 0 1 0 * ∏ i, Real.sign (Real.sinh (v i-a)*gaussianRegularProcess (v i) ω))
        ∂gaussianCoefficientMeasure) a := by
  let l : Filter ℝ := 𝓝[≠] 0
  let V (ω : ℕ → ℝ) (i : ι) := Real.sinh (v i-a)*gaussianRegularProcess (v i) ω
  let B (h : ℝ) (ω : ℕ → ℝ) :=
    gaussianSignAverage (Real.sinh h * gaussianRegularProcess (a+h) ω) (V ω)
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun h => a+h) l (𝓝 a) := by
    have hc : Tendsto (fun _ : ℝ => a) l (𝓝 a) := tendsto_const_nhds
    simpa only [add_zero] using hc.add hh
  have hV : Measurable V := measurable_pi_lambda _ (fun i =>
    measurable_const.mul (measurable_gaussianRegularProcess (v i)))
  have hB (h : ℝ) : Measurable (B h) := by
    have hC : Measurable (fun ω => Real.sinh h * gaussianRegularProcess (a+h) ω) :=
      measurable_const.mul (measurable_gaussianRegularProcess (a+h))
    have hm := (measurable_gaussianSignAverage (ι := ι)).comp (hC.prodMk hV)
    simpa only [B, Function.comp_def] using hm
  have hs : Tendsto Real.sinh l (𝓝 0) := by
    simpa only [Real.sinh_zero] using (Real.continuous_sinh.tendsto 0).comp hh
  have hlim : ∀ᵐ ω ∂gaussianCoefficientMeasure, Tendsto (fun h => B h ω) l
      (𝓝 (gaussianPDFReal 0 1 0 * ∏ i, Real.sign (V ω i))) := by
    filter_upwards [ae_all_iff.mpr (fun i : ι => gaussianRegularProcess_ne_zero_ae (v i))] with ω hω
    have hx := ((gaussianRegularProcess_continuous ω).tendsto a).comp ht
    have hc : Tendsto (fun h => Real.sinh h*gaussianRegularProcess (a+h) ω) l (𝓝 0) := by
      simpa only [zero_mul] using hs.mul hx
    apply tendsto_gaussianSignAverage hc tendsto_const_nhds
    intro i
    refine mul_ne_zero (fun h => hv i (sub_eq_zero.mp ?_)) (hω i)
    exact Real.sinh_injective (h.trans Real.sinh_zero.symm)
  have hI := tendsto_integral_gaussianRegularProcess_mul_of_bounded ht hB
    (fun h ω => norm_gaussianSignAverage_le (Real.sinh h * gaussianRegularProcess (a+h) ω) (V ω)) hlim
  have hd : Tendsto (fun h : ℝ => h⁻¹ * Real.sinh h) l (𝓝 1) := by
    simpa only [l, zero_add, Real.sinh_zero, Real.cosh_zero, sub_zero, smul_eq_mul] using
      (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  have ha := (hd.const_mul 2).mul hI
  simp only [mul_one] at ha
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ha.congr'
  filter_upwards with h
  rw [smul_eq_mul, gaussianSignMomentWithLead_sub_eq_average]
  change 2 * (h⁻¹ * Real.sinh h) * _ = h⁻¹ * ((2*Real.sinh h) * _)
  ring

end KacLimitSet2611
