import KacLimitSet2611.GaussianSechContinuity
import KacLimitSet2611.GaussianValueMoments

/-! Mean continuity of the actual process and convergence against bounded weights. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace KacLimitSet2611

theorem integrable_gaussianRegularProcess (t : ℝ) :
    Integrable (gaussianRegularProcess t) gaussianCoefficientMeasure :=
  (gaussianRegularProcess_standardLaw t).hasGaussianLaw.memLp_two.integrable (by norm_num)

private theorem integral_norm_le_lp_two_norm (f : Lp ℝ 2 gaussianCoefficientMeasure) :
    (∫ ω, ‖f ω‖ ∂gaussianCoefficientMeasure) ≤ ‖f‖ := by
  have hf := Lp.memLp f
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => norm_nonneg _))
    hf.aestronglyMeasurable.norm]
  simp only [ofReal_norm, ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
  exact ENNReal.toReal_mono hf.2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hf.aestronglyMeasurable)

theorem integral_norm_gaussianRegularProcess_sub_le (t a : ℝ) :
    (∫ ω, ‖gaussianRegularProcess t ω - gaussianRegularProcess a ω‖
      ∂gaussianCoefficientMeasure) ≤ ‖gaussianSechL2 t - gaussianSechL2 a‖ := by
  have he : (fun ω => (gaussianSechL2 t - gaussianSechL2 a) ω) =ᵐ[gaussianCoefficientMeasure]
      fun ω => gaussianRegularProcess t ω - gaussianRegularProcess a ω := by
    filter_upwards [Lp.coeFn_sub (gaussianSechL2 t) (gaussianSechL2 a),
      gaussianSechL2_ae_regular t, gaussianSechL2_ae_regular a] with ω h ht ha
    rw [h, Pi.sub_apply, ht, ha]
  exact (integral_congr_ae (he.mono (fun _ h => congrArg norm h))).symm.trans_le
    (integral_norm_le_lp_two_norm _)

theorem tendsto_integral_norm_gaussianRegularProcess_sub (a : ℝ) :
    Tendsto (fun t => ∫ ω, ‖gaussianRegularProcess t ω - gaussianRegularProcess a ω‖
      ∂gaussianCoefficientMeasure) (𝓝 a) (𝓝 0) := by
  have ht : Tendsto (fun t => ‖gaussianSechL2 t - gaussianSechL2 a‖) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((continuous_gaussianSechL2.tendsto a).sub_const (gaussianSechL2 a)).norm
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun t => integral_norm_gaussianRegularProcess_sub_le t a) ht

theorem tendsto_integral_gaussianRegularProcess_mul_of_bounded {α : Type*}
    {l : Filter α} [l.IsCountablyGenerated] {t : α → ℝ} {a C : ℝ}
    (ht : Tendsto t l (𝓝 a)) {B : α → (ℕ → ℝ) → ℝ} {B₀ : (ℕ → ℝ) → ℝ}
    (hm : ∀ x, Measurable (B x)) (hb : ∀ x ω, ‖B x ω‖ ≤ C)
    (hl : ∀ᵐ ω ∂gaussianCoefficientMeasure, Tendsto (fun x => B x ω) l (𝓝 (B₀ ω))) :
    Tendsto (fun x => ∫ ω, gaussianRegularProcess (t x) ω * B x ω ∂gaussianCoefficientMeasure) l
      (𝓝 (∫ ω, gaussianRegularProcess a ω * B₀ ω ∂gaussianCoefficientMeasure)) := by
  let X (x : α) := gaussianRegularProcess (t x)
  let Y := gaussianRegularProcess a
  let D (x : α) (ω : ℕ → ℝ) := (X x ω - Y ω)*B x ω
  have hi (s : ℝ) (x : α) :
      Integrable (fun ω => gaussianRegularProcess s ω * B x ω) gaussianCoefficientMeasure := by
    apply ((integrable_gaussianRegularProcess s).norm.mul_const C).mono'
      ((measurable_gaussianRegularProcess s).mul (hm x)).aestronglyMeasurable
    filter_upwards with ω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x ω) (norm_nonneg _)
  have hD (x : α) : Integrable (D x) gaussianCoefficientMeasure := by
    simpa only [X, Y, D, sub_mul] using (hi (t x) x).sub (hi a x)
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianCoefficientMeasure) (F := fun x ω => Y ω * B x ω)
    (f := fun ω => Y ω * B₀ ω) (fun ω => ‖Y ω‖*C)
    (Eventually.of_forall (fun x => (hi a x).aestronglyMeasurable))
    (Eventually.of_forall (fun x => Eventually.of_forall (fun ω => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb x ω) (norm_nonneg _))))
    ((integrable_gaussianRegularProcess a).norm.mul_const C)
    (hl.mono (fun _ h => tendsto_const_nhds.mul h))
  have herr : Tendsto (fun x => ∫ ω, D x ω ∂gaussianCoefficientMeasure) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hbound (x : α) :
        ‖∫ ω, D x ω ∂gaussianCoefficientMeasure‖ ≤
          (∫ ω, ‖X x ω - Y ω‖ ∂gaussianCoefficientMeasure)*C := by
      calc
        _ ≤ ∫ ω, ‖D x ω‖ ∂gaussianCoefficientMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ‖X x ω - Y ω‖*C ∂gaussianCoefficientMeasure := by
          refine integral_mono (hD x).norm
            (((integrable_gaussianRegularProcess (t x)).sub (integrable_gaussianRegularProcess a)).norm.mul_const C)
            (fun ω => ?_)
          simp only [D, norm_mul]
          exact mul_le_mul_of_nonneg_left (hb x ω) (norm_nonneg _)
        _ = _ := integral_mul_const _ _
    exact squeeze_zero (fun _ => norm_nonneg _) hbound
      (by simpa only [zero_mul] using ((tendsto_integral_norm_gaussianRegularProcess_sub a).comp ht).mul_const C)
  have hsum := hmain.add herr
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards with x
  rw [← integral_add (hi a x) (hD x)]
  apply integral_congr_ae
  filter_upwards with ω
  dsimp only [X,Y,D]
  ring

end KacLimitSet2611
