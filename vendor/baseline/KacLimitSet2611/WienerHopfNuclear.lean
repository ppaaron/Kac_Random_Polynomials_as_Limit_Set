import KacLimitSet2611.WienerHopfFeatureEnergy

/-! An explicit absolutely summable rank-one expansion of the actual operator.
Convergence is in operator norm, and its total rank-one mass is exactly L/pi. -/

open MeasureTheory Filter Finset InnerProductSpace
open scoped Topology

namespace KacLimitSet2611

noncomputable def whRankOneTerm (L : ℝ) (n : ℕ) :
    Lp ℝ 2 (whWindowMeasure L) →L[ℝ] Lp ℝ 2 (whWindowMeasure L) :=
  (1/Real.pi) • rankOne ℝ (whFeatureL2 L n) (whFeatureL2 L n)

noncomputable def whFeatureSection (L : ℝ) (N : ℕ) :
    Lp ℝ 2 (whWindowMeasure L) →L[ℝ] Lp ℝ 2 (whWindowMeasure L) :=
  ∑ n ∈ range N, whRankOneTerm L n

theorem norm_whRankOneTerm (L : ℝ) (n : ℕ) :
    ‖whRankOneTerm L n‖ = (1/Real.pi)*‖whFeatureL2 L n‖^2 := by
  simp only [whRankOneTerm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1/Real.pi by positivity), norm_rankOne, pow_two]

theorem summable_norm_whRankOneTerm (L : ℝ) : Summable (fun n => ‖whRankOneTerm L n‖) := by
  simpa only [norm_whRankOneTerm] using (summable_whFeatureL2_energy L).mul_left (1/Real.pi)

theorem summable_whRankOneTerm (L : ℝ) : Summable (whRankOneTerm L) :=
  (summable_norm_whRankOneTerm L).of_norm

theorem hasSum_norm_whRankOneTerm (L : ℝ) (hL : 0 ≤ L) :
    HasSum (fun n => ‖whRankOneTerm L n‖) (L/Real.pi) := by
  convert (hasSum_whFeatureL2_energy L hL).mul_left (1/Real.pi) using 1
  · ext n
    exact norm_whRankOneTerm L n
  · ring

theorem whRankOneTerm_inner (L : ℝ) (n : ℕ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    inner ℝ (whRankOneTerm L n f) g = (1/Real.pi)*
      (∫ x, sechFeature n x*f x ∂whWindowMeasure L)*
      (∫ x, sechFeature n x*g x ∂whWindowMeasure L) := by
  simp only [whRankOneTerm, ContinuousLinearMap.smul_apply, rankOne_apply,
    real_inner_smul_left, whFeatureL2_inner]
  ring

theorem integral_sechSection_eq_sum_prod {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (N : ℕ) :
    (∫ z : ℝ × ℝ, sechSection N z.1 z.2*(f z.1*g z.2) ∂μ.prod μ) =
      ∑ n ∈ range N, (∫ x, sechFeature n x*f x ∂μ)*(∫ x, sechFeature n x*g x ∂μ) := by
  have he : (fun z : ℝ × ℝ => sechSection N z.1 z.2*(f z.1*g z.2)) =
      fun z => ∑ n ∈ range N, (sechFeature n z.1*f z.1)*(sechFeature n z.2*g z.2) := by
    funext z
    simp only [sechSection, sum_mul]
    apply sum_congr rfl
    intro n _
    ring
  rw [he, integral_finset_sum]
  · apply sum_congr rfl
    intro n _
    exact integral_prod_mul (μ := μ) (ν := μ)
      (fun x => sechFeature n x*f x) (fun x => sechFeature n x*g x)
  · intro n _
    exact (integrable_sechFeature_mul hf n).mul_prod (integrable_sechFeature_mul hg n)

theorem whFeatureSection_inner (L : ℝ) (N : ℕ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    inner ℝ (whFeatureSection L N f) g = (1/Real.pi)*
      (∫ z : ℝ × ℝ, sechSection N z.1 z.2*(f z.1*g z.2)
        ∂(whWindowMeasure L).prod (whWindowMeasure L)) := by
  letI := whWindowMeasure_finite L
  rw [integral_sechSection_eq_sum_prod ((Lp.memLp f).integrable (by norm_num))
    ((Lp.memLp g).integrable (by norm_num))]
  simp only [whFeatureSection, ContinuousLinearMap.sum_apply, sum_inner,
    whRankOneTerm_inner, mul_sum, mul_assoc]

theorem tendsto_whFeatureSection_inner (L : ℝ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    Tendsto (fun N => inner ℝ (whFeatureSection L N f) g) atTop
      (𝓝 (inner ℝ (whOperator L f) g)) := by
  letI := whWindowMeasure_finite L
  have hd := (tendsto_integral_sechSection ((Lp.memLp f).integrable (by norm_num))
    ((Lp.memLp g).integrable (by norm_num))).const_mul (1/Real.pi)
  simpa only [whFeatureSection_inner, whOperator_inner, whBilinear, whDensity,
    mul_assoc, integral_const_mul] using hd

/-- The operator-norm sum equals the previously constructed integral operator. -/
theorem tsum_whRankOneTerm_eq_operator (L : ℝ) :
    (∑' n, whRankOneTerm L n) = whOperator L := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  have hs := (summable_whRankOneTerm L).hasSum.tendsto_sum_nat
  have hc : Continuous (fun A : Lp ℝ 2 (whWindowMeasure L) →L[ℝ]
      Lp ℝ 2 (whWindowMeasure L) => inner ℝ (A f) g) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  exact tendsto_nhds_unique ((hc.tendsto _).comp hs) (tendsto_whFeatureSection_inner L f g)

theorem hasSum_whRankOneTerm (L : ℝ) : HasSum (whRankOneTerm L) (whOperator L) := by
  rw [← tsum_whRankOneTerm_eq_operator]
  exact (summable_whRankOneTerm L).hasSum

/-- Finite-rank sections converge in operator norm, not merely pointwise. -/
theorem tendsto_whFeatureSection (L : ℝ) :
    Tendsto (whFeatureSection L) atTop (𝓝 (whOperator L)) :=
  (hasSum_whRankOneTerm L).tendsto_sum_nat

end KacLimitSet2611
