import KacLimitSet2611.GaussianSignAverage
import KacLimitSet2611.GaussianShiftedSigns
import KacLimitSet2611.GaussianZeroIntervals

/-! A localized derivative for shifting one sign in a finite product. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι]

noncomputable def shiftedGaussianSignDifference (a : ℝ) (v : ι → ℝ) (c : ℝ)
    (d : ι → ℝ) (ω : ℕ → ℝ) : ℝ :=
  (Real.sign (gaussianRegularProcess a ω+c)-Real.sign (gaussianRegularProcess a ω)) *
    shiftedGaussianSignProduct v d ω

theorem integrable_shiftedGaussianSignDifference (a : ℝ) (v : ι → ℝ) (c : ℝ) (d : ι → ℝ) :
    Integrable (shiftedGaussianSignDifference a v c d) gaussianCoefficientMeasure := by
  have hm := measurable_realSign.comp (measurable_gaussianRegularProcess a)
  have hm' : Measurable (fun ω => Real.sign (gaussianRegularProcess a ω + c)) :=
    measurable_realSign.comp ((measurable_gaussianRegularProcess a).add measurable_const)
  apply (integrable_const (2 : ℝ)).mono'
    ((hm'.sub hm).mul (measurable_shiftedGaussianSignProduct v d)).aestronglyMeasurable
  filter_upwards with ω
  change ‖(Real.sign (gaussianRegularProcess a ω+c)-Real.sign (gaussianRegularProcess a ω)) *
    shiftedGaussianSignProduct v d ω‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul]
  have he := (abs_sub _ _).trans (add_le_add (abs_realSign_le_one (gaussianRegularProcess a ω+c))
    (abs_realSign_le_one (gaussianRegularProcess a ω)))
  exact (mul_le_mul he (abs_shiftedGaussianSignProduct_le_one v d ω) (abs_nonneg _) (by positivity)).trans_eq
    (by norm_num)

theorem integral_shiftedGaussianSignDifference_eq_average (a : ℝ) (v : ι → ℝ)
    (c : ℝ) (d : ι → ℝ) :
    (∫ ω, shiftedGaussianSignDifference a v c d ω ∂gaussianCoefficientMeasure) =
      (2*c) * ∫ ω, gaussianSignAverage c
        (fun i => Real.sinh (v i-a)*gaussianRegularProcess (v i) ω + Real.cosh (v i-a)*d i)
        ∂gaussianCoefficientMeasure := by
  let V (ω : ℕ → ℝ) (i : ι) := Real.sinh (v i-a)*gaussianRegularProcess (v i) ω + Real.cosh (v i-a)*d i
  let F (f : ℝ → ℝ) := (Real.sign (f a+c)-Real.sign (f a)) * ∏ i, Real.sign (f (v i)+d i)
  let G (p : ℝ × (ℕ → ℝ)) :=
    (Real.sign (p.1+c)-Real.sign p.1) * ∏ i, Real.sign (p.1+V p.2 i)
  have hmF : Measurable F :=
    ((measurable_realSign.comp ((measurable_pi_apply a).add measurable_const)).sub
      (measurable_realSign.comp (measurable_pi_apply a))).mul
      (Finset.measurable_prod _ (fun i _ => measurable_realSign.comp
        ((measurable_pi_apply (v i)).add measurable_const)))
  have heG : F ∘ gaussianOneSiteReconstruction a = G := by
    funext p
    have hs (i : ι) : Real.sign (gaussianOneSiteReconstruction a p (v i)+d i) =
        Real.sign (p.1+V p.2 i) := by
      have hp : 0 < sechCovariance (v i) a := inv_pos.mpr (Real.cosh_pos _)
      have he : gaussianOneSiteReconstruction a p (v i)+d i =
          sechCovariance (v i) a * (p.1+V p.2 i) := by
        rw [gaussianOneSiteReconstruction_eq_sech_mul]
        simp only [V, sechCovariance, mul_add]
        field_simp [ne_of_gt (Real.cosh_pos (v i-a))]
        ring
      rw [he, realSign_mul_of_pos hp]
    simp only [Function.comp_apply, F, G, gaussianOneSiteReconstruction_at_site, hs]
  have hiG : Integrable G ((gaussianReal 0 1).prod gaussianCoefficientMeasure) := by
    rw [← heG]
    apply (integrable_const (2 : ℝ)).mono'
      (hmF.comp (measurable_gaussianOneSiteReconstruction a)).aestronglyMeasurable
    filter_upwards with p
    rw [heG, Real.norm_eq_abs]
    dsimp only [G]
    rw [abs_mul]
    have he := (abs_sub _ _).trans (add_le_add (abs_realSign_le_one (p.1+c)) (abs_realSign_le_one p.1))
    exact (mul_le_mul he (abs_prod_realSign_le_one _ _) (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
  change (∫ ω, F (fun t => gaussianRegularProcess t ω) ∂gaussianCoefficientMeasure) = _
  rw [integral_gaussianPath_eq_oneSite_reconstruction a hmF]
  change (∫ p, (F ∘ gaussianOneSiteReconstruction a) p ∂((gaussianReal 0 1).prod gaussianCoefficientMeasure)) = _
  rw [heG, integral_prod_symm G hiG, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  exact integral_standardGaussian_sign_sub_mul_prod (c := c) (V ω)

set_option maxHeartbeats 400000 in
theorem tendsto_integral_shiftedGaussianSignDifference (a : ℝ) (v d : ι → ℝ)
    (hv : ∀ i, v i ≠ a) (c : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ ω, shiftedGaussianSignDifference a v (h*c) (fun i => h*d i) ω
      ∂gaussianCoefficientMeasure) (𝓝[≠] 0)
      (𝓝 ((2*c) * ∫ ω, gaussianPDFReal 0 1 0 *
        ∏ i, Real.sign (Real.sinh (v i-a)*gaussianRegularProcess (v i) ω) ∂gaussianCoefficientMeasure)) := by
  let l : Filter ℝ := 𝓝[≠] 0
  let V (h : ℝ) (ω : ℕ → ℝ) (i : ι) :=
    Real.sinh (v i-a)*gaussianRegularProcess (v i) ω + Real.cosh (v i-a)*(h*d i)
  let B (h : ℝ) (ω : ℕ → ℝ) := gaussianSignAverage (h*c) (V h ω)
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm (h : ℝ) : Measurable (B h) := by
    have hV : Measurable (V h) := measurable_pi_lambda _ (fun i =>
      (measurable_const.mul (measurable_gaussianRegularProcess (v i))).add measurable_const)
    have hc : Measurable (fun _ : ℕ → ℝ => h*c) := measurable_const
    have hm := (measurable_gaussianSignAverage (ι := ι)).comp (hc.prodMk hV)
    simpa only [B, Function.comp_def] using hm
  have hp : ∀ᵐ ω ∂gaussianCoefficientMeasure,
      Tendsto (fun h => B h ω) l (𝓝 (gaussianPDFReal 0 1 0 *
        ∏ i, Real.sign (Real.sinh (v i-a)*gaussianRegularProcess (v i) ω))) := by
    filter_upwards [ae_all_iff.mpr (fun i : ι => gaussianRegularProcess_ne_zero_ae (v i))] with ω hω
    have hc : Tendsto (fun h => h*c) l (𝓝 0) := by
      simpa only [zero_mul] using hh.mul_const c
    have hv' : Tendsto (fun h => V h ω) l
        (𝓝 (fun i => Real.sinh (v i-a)*gaussianRegularProcess (v i) ω)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have hd : Continuous fun (h : ℝ) => V h ω i := by
        dsimp only [V]
        fun_prop
      simpa only [V, zero_mul, mul_zero, add_zero] using (hd.tendsto 0).comp hh
    apply tendsto_gaussianSignAverage hc hv'
    exact fun i => mul_ne_zero (fun h => hv i (sub_eq_zero.mp
      (Real.sinh_injective (h.trans Real.sinh_zero.symm)))) (hω i)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := gaussianCoefficientMeasure)
    (F := B) (fun _ => gaussianPDFReal 0 1 0)
    (Eventually.of_forall (fun h => (hm h).aestronglyMeasurable))
    (Eventually.of_forall (fun h => Eventually.of_forall (fun ω => norm_gaussianSignAverage_le _ _)))
    (integrable_const _) hp
  apply (hi.const_mul (2*c)).congr'
  filter_upwards [self_mem_nhdsWithin (s := {0}ᶜ) (a := (0:ℝ))] with h he
  have hn : h ≠ 0 := he
  rw [integral_shiftedGaussianSignDifference_eq_average]
  change (2*c)*(∫ ω, B h ω ∂gaussianCoefficientMeasure) =
    h⁻¹ * ((2*(h*c)) * (∫ ω, B h ω ∂gaussianCoefficientMeasure))
  field_simp

end KacLimitSet2611
