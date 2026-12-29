import KacLimitSet2611.GaussianSignMomentDerivative
import KacLimitSet2611.GaussianOrderedSignKernel

/-! The ordered sign moment tends to zero when its first site goes to minus infinity. -/

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem tendsto_gaussianSignMomentWithLead_atBot {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Tendsto (fun t => gaussianSignMomentWithLead t v) atBot (𝓝 0) := by
  let P := (gaussianReal 0 1).prod gaussianCoefficientMeasure
  let F (t : ℝ) (p : ℝ × (ℕ → ℝ)) :=
    Real.sign p.1 * ∏ i, Real.sign (gaussianOneSiteReconstruction t p (v i))
  let G (p : ℝ × (ℕ → ℝ)) := Real.sign p.1 * ∏ i, Real.sign (gaussianRegularProcess (v i) p.2)
  have hm (t : ℝ) : Measurable (F t) := (measurable_realSign.comp measurable_fst).mul
    (Finset.measurable_prod _ (fun i _ => measurable_realSign.comp
      ((measurable_pi_apply (v i)).comp (measurable_gaussianOneSiteReconstruction t))))
  have hb (t : ℝ) (p : ℝ × (ℕ → ℝ)) : ‖F t p‖ ≤ 1 := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (abs_realSign_le_one _) (abs_nonneg _) (abs_prod_realSign_le_one _ _)
  have hP : P.map Prod.snd = gaussianCoefficientMeasure := by
    dsimp only [P]
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hnonzero : ∀ᵐ p ∂P, ∀ i, gaussianRegularProcess (v i) p.2 ≠ 0 := by
    have h : ∀ᵐ ω ∂P.map Prod.snd, ∀ i, gaussianRegularProcess (v i) ω ≠ 0 := by
      rw [hP]
      exact ae_all_iff.mpr (fun i => gaussianRegularProcess_ne_zero_ae (v i))
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hpt : ∀ᵐ p ∂P, Tendsto (fun t => F t p) atBot (𝓝 (G p)) := by
    filter_upwards [hnonzero] with p hp
    have hs (i : ι) : Tendsto (fun t => Real.sign (gaussianOneSiteReconstruction t p (v i)))
        atBot (𝓝 (Real.sign (gaussianRegularProcess (v i) p.2))) := by
      have hgap : Tendsto (fun t => v i-t) atBot atTop :=
        tendsto_atTop.mpr (fun bound => (eventually_le_atBot (v i-bound)).mono (fun t ht => by linarith))
      have ht : Tendsto (fun t => Real.sinh (v i-t)) atBot atTop :=
        Real.sinhOrderIso.tendsto_atTop.comp hgap
      have hz : Tendsto (fun t => p.1*(Real.sinh (v i-t))⁻¹+gaussianRegularProcess (v i) p.2)
          atBot (𝓝 (gaussianRegularProcess (v i) p.2)) := by
        simpa only [mul_zero,zero_add] using
          ((tendsto_inv_atTop_zero.comp ht).const_mul p.1).add
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => gaussianRegularProcess (v i) p.2) atBot
              (𝓝 (gaussianRegularProcess (v i) p.2)))
      apply (tendsto_realSign_of_nonzero hz (hp i)).congr'
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t hpos
      have hsech : 0 < sechCovariance (v i) t := inv_pos.mpr (Real.cosh_pos _)
      rw [gaussianOneSiteReconstruction_eq_sech_mul, realSign_mul_of_pos hsech]
      have he : Real.sinh (v i-t) *
          (p.1*(Real.sinh (v i-t))⁻¹+gaussianRegularProcess (v i) p.2) =
            p.1+Real.sinh (v i-t)*gaussianRegularProcess (v i) p.2 := by
        field_simp [hpos.ne']
      rw [← he, realSign_mul_of_pos hpos]
    exact (tendsto_finset_prod _ (fun i _ => hs i)).const_mul (Real.sign p.1)
  have hl := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (F := F) (f := G) (fun _ => 1) (Eventually.of_forall (fun t => (hm t).aestronglyMeasurable))
    (Eventually.of_forall (fun t => Eventually.of_forall (hb t))) (integrable_const _) hpt
  have hzero : (∫ p, G p ∂P) = 0 := by
    rw [show (∫ p, G p ∂P) = _ from integral_prod_mul Real.sign
      (fun ω => ∏ i, Real.sign (gaussianRegularProcess (v i) ω)),
      integral_standardGaussian_realSign, zero_mul]
  rw [hzero] at hl
  apply hl.congr'
  filter_upwards with t
  let H (f : ℝ → ℝ) := Real.sign (f t)*∏ i, Real.sign (f (v i))
  have hH : Measurable H := (measurable_realSign.comp (measurable_pi_apply t)).mul
    (Finset.measurable_prod _ (fun i _ => measurable_realSign.comp (measurable_pi_apply (v i))))
  unfold gaussianSignMomentWithLead
  change _ = ∫ ω, H (fun u => gaussianRegularProcess u ω) ∂gaussianCoefficientMeasure
  rw [integral_gaussianPath_eq_oneSite_reconstruction t hH]
  simp only [F, P, H, gaussianOneSiteReconstruction_at_site]

end KacLimitSet2611
