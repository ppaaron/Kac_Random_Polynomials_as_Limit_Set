import KacLimitSet2611.GaussianSignDifference

/-! Measurability and the small-shift limit of the bounded sign average. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal

namespace KacLimitSet2611

theorem tendsto_realSign_of_nonzero {α : Type*} {l : Filter α} {f : α → ℝ} {z : ℝ}
    (hf : Tendsto f l (𝓝 z)) (hz : z ≠ 0) :
    Tendsto (fun x => Real.sign (f x)) l (𝓝 (Real.sign z)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hz with hn | hp
  · filter_upwards [(tendsto_order.mp hf).2 0 hn] with x hx
    rw [Real.sign_of_neg hn, Real.sign_of_neg hx]
  · filter_upwards [(tendsto_order.mp hf).1 0 hp] with x hx
    rw [Real.sign_of_pos hp, Real.sign_of_pos hx]

variable {ι : Type*} [Fintype ι]

private noncomputable def gaussianSignAverageIntegrand (c : ℝ) (v : ι → ℝ) (r : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (-c*r) * ∏ i, Real.sign (-c*r + v i)

noncomputable def gaussianSignAverage (c : ℝ) (v : ι → ℝ) : ℝ :=
  ∫ r in (0:ℝ)..1, gaussianSignAverageIntegrand c v r

private theorem measurable_gaussianSignAverageIntegrand :
    Measurable (fun p : (ℝ × (ι → ℝ)) × ℝ => gaussianSignAverageIntegrand p.1.1 p.1.2 p.2) := by
  have h : Measurable (fun p : (ℝ × (ι → ℝ)) × ℝ => -p.1.1*p.2) :=
    (measurable_fst.comp measurable_fst).neg.mul measurable_snd
  exact ((measurable_gaussianPDFReal 0 1).comp h).mul (Finset.measurable_prod _ (fun i _ =>
    measurable_realSign.comp (h.add ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))))

theorem measurable_gaussianSignAverage :
    Measurable (fun p : ℝ × (ι → ℝ) => gaussianSignAverage p.1 p.2) := by
  simp only [gaussianSignAverage, intervalIntegral.integral_of_le zero_le_one]
  exact measurable_gaussianSignAverageIntegrand.stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_gaussianSignAverageIntegrand_le (c : ℝ) (v : ι → ℝ) (r : ℝ) :
    ‖gaussianSignAverageIntegrand c v r‖ ≤ gaussianPDFReal 0 1 0 := by
  rw [gaussianSignAverageIntegrand, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  have h := mul_le_mul_of_nonneg_left (abs_prod_realSign_le_one Finset.univ (fun i => -c*r+v i))
    (gaussianPDFReal_nonneg 0 1 (-c*r))
  exact (h.trans_eq (mul_one _)).trans (standardGaussianPDFReal_le_at_zero _)

theorem norm_gaussianSignAverage_le (c : ℝ) (v : ι → ℝ) :
    ‖gaussianSignAverage c v‖ ≤ gaussianPDFReal 0 1 0 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (fun r _ => norm_gaussianSignAverageIntegrand_le c v r)
  simpa only [gaussianSignAverage, sub_zero, abs_one, mul_one] using h

private theorem tendsto_gaussianSignAverageIntegrand {α : Type*} {l : Filter α}
    {c : α → ℝ} {v : α → ι → ℝ} {v₀ : ι → ℝ} (hc : Tendsto c l (𝓝 0))
    (hv : Tendsto v l (𝓝 v₀)) (hn : ∀ i, v₀ i ≠ 0) (r : ℝ) :
    Tendsto (fun x => gaussianSignAverageIntegrand (c x) (v x) r) l
      (𝓝 (gaussianPDFReal 0 1 0 * ∏ i, Real.sign (v₀ i))) := by
  have harg : Tendsto (fun x => -c x*r) l (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using hc.neg.mul_const r
  have hpdf := (continuous_standardGaussianPDFReal.tendsto 0).comp harg
  have hsign (i : ι) : Tendsto (fun x => Real.sign (-c x*r + v x i)) l (𝓝 (Real.sign (v₀ i))) := by
    apply tendsto_realSign_of_nonzero _ (hn i)
    simpa only [zero_add] using harg.add (tendsto_pi_nhds.mp hv i)
  exact hpdf.mul (tendsto_finset_prod Finset.univ (fun i _ => hsign i))

private theorem measurable_gaussianSignAverageIntegrand_section (c : ℝ) (v : ι → ℝ) :
    Measurable (gaussianSignAverageIntegrand c v) := by
  have harg : Measurable (fun r : ℝ => -c*r) := measurable_const.mul measurable_id
  unfold gaussianSignAverageIntegrand
  exact ((measurable_gaussianPDFReal 0 1).comp harg).mul
    (Finset.measurable_prod _ (fun i _ => measurable_realSign.comp (harg.add measurable_const)))

theorem tendsto_gaussianSignAverage {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {c : α → ℝ} {v : α → ι → ℝ} {v₀ : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) (hv : Tendsto v l (𝓝 v₀)) (hn : ∀ i, v₀ i ≠ 0) :
    Tendsto (fun x => gaussianSignAverage (c x) (v x)) l
      (𝓝 (gaussianPDFReal 0 1 0 * ∏ i, Real.sign (v₀ i))) := by
  have hl := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := 1)
    (F := fun x => gaussianSignAverageIntegrand (c x) (v x))
    (f := fun _ => gaussianPDFReal 0 1 0 * ∏ i, Real.sign (v₀ i))
    (fun _ => gaussianPDFReal 0 1 0)
    (Eventually.of_forall (fun x => (measurable_gaussianSignAverageIntegrand_section (c x) (v x)).aestronglyMeasurable))
    (Eventually.of_forall (fun x => Eventually.of_forall (fun r _ =>
      norm_gaussianSignAverageIntegrand_le (c x) (v x) r)))
    intervalIntegrable_const
    (Eventually.of_forall (fun r _ => tendsto_gaussianSignAverageIntegrand hc hv hn r))
  simpa only [gaussianSignAverage, intervalIntegral.integral_const, sub_zero, one_smul] using hl

theorem integral_standardGaussian_sign_sub_mul_prod {c : ℝ} (v : ι → ℝ) :
    (∫ x : ℝ, (Real.sign (x+c) - Real.sign x)*(∏ i, Real.sign (x+v i))
      ∂gaussianReal 0 1) = (2*c) * gaussianSignAverage c v :=
  integral_standardGaussian_sign_sub c (fun x => ∏ i, Real.sign (x+v i))

end KacLimitSet2611
