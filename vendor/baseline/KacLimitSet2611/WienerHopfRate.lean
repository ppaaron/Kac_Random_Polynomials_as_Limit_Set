import KacLimitSet2611.WienerHopfRemainder

/-! A certified geometric approximation rate on each fixed finite interval.
The tail mass is an exact one-dimensional integral, not a numerical estimate. -/

open MeasureTheory Filter Finset Set
open scoped Topology

namespace KacLimitSet2611

theorem tanh_mono_for_feature {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  apply (Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
    ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩).mp
  simpa only [Real.artanh_tanh] using hxy

theorem sechFeature_add (n N : ℕ) (x : ℝ) :
    sechFeature (n+N) x = sechFeature n x * Real.tanh x ^ N := by
  simp only [sechFeature, pow_add, mul_assoc]

theorem sechSection_diag_tail (N : ℕ) (x : ℝ) :
    1-sechSection N x x = (Real.tanh x ^ N)^2 := by
  have hfull : HasSum (fun n => sechFeature n x*sechFeature n x) 1 := by
    simpa only [sub_self, Real.cosh_zero, inv_one] using hasSum_sechFeature x x
  have htail := (hasSum_nat_add_iff' N).mpr hfull
  have hscale : HasSum (fun n => sechFeature (n+N) x*sechFeature (n+N) x)
      ((Real.tanh x ^ N)^2) := by
    convert hfull.mul_right ((Real.tanh x ^ N)^2) using 1
    · ext n
      rw [sechFeature_add]
      ring
    · ring
  exact htail.unique hscale

theorem integrable_sechSection_diag {μ : Measure ℝ} [IsFiniteMeasure μ] (N : ℕ) :
    Integrable (fun x => sechSection N x x) μ := by
  have hm : MemLp (fun x => sechSection N x x) 1 μ := by
    apply MemLp.of_bound ((continuous_sechSection_pair N).comp
      (continuous_id.prodMk continuous_id)).aestronglyMeasurable 1
    exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using sechSection_abs_le_one N x x)
  exact hm.integrable le_rfl

/-- Exact remaining positive trace after N feature modes. -/
theorem whFeatureSection_tail_mass_eq_integral (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    L/Real.pi-∑ n ∈ range N, ‖whRankOneTerm L n‖ =
      (1/Real.pi)*(∫ x, (Real.tanh x ^ N)^2 ∂whWindowMeasure L) := by
  letI := whWindowMeasure_finite L
  calc
    _ = (1/Real.pi)*(L-∫ x, sechSection N x x ∂whWindowMeasure L) := by
      rw [integral_sechSection_diag]
      simp_rw [← whFeatureL2_norm_sq, norm_whRankOneTerm]
      rw [← mul_sum]
      ring
    _ = (1/Real.pi)*(∫ x, 1-sechSection N x x ∂whWindowMeasure L) := by
      rw [integral_sub (integrable_const 1) (integrable_sechSection_diag N),
        integral_const, whWindowMeasure_real_univ L hL]
      simp only [smul_eq_mul, mul_one]
    _ = _ := by simp only [sechSection_diag_tail]

theorem integral_tanh_feature_tail_le (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    (∫ x, (Real.tanh x ^ N)^2 ∂whWindowMeasure L) ≤ L*(Real.tanh L ^ N)^2 := by
  letI := whWindowMeasure_finite L
  have hfun : (fun x : ℝ => (Real.tanh x ^ N)^2) = fun x => 1-sechSection N x x := by
    funext x
    exact (sechSection_diag_tail N x).symm
  have hi : Integrable (fun x => (Real.tanh x ^ N)^2) (whWindowMeasure L) := by
    rw [hfun]
    exact (integrable_const 1).sub (integrable_sechSection_diag N)
  have hb : (∫ x, (Real.tanh x ^ N)^2 ∂whWindowMeasure L) ≤
      ∫ x, (Real.tanh L ^ N)^2 ∂whWindowMeasure L := by
    apply integral_mono_ae hi (integrable_const _)
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact ae_of_all _ (fun x hx => by
      have hx0 : 0 ≤ Real.tanh x := by
        simpa only [Real.tanh_zero] using tanh_mono_for_feature hx.1
      exact pow_le_pow_left₀ (pow_nonneg hx0 N) (pow_le_pow_left₀ hx0
        (tanh_mono_for_feature hx.2) N) 2)
  simpa only [integral_const, smul_eq_mul, whWindowMeasure_real_univ L hL] using hb

/-- An explicit operator-norm error bound for every N, including the empty section. -/
theorem whFeatureSection_error_geometric (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    ‖whOperator L-whFeatureSection L N‖ ≤ (L/Real.pi)*(Real.tanh L ^ N)^2 := by
  have hb := whFeatureSection_error_bound L hL N
  rw [whFeatureSection_tail_mass_eq_integral L hL N] at hb
  have hi := mul_le_mul_of_nonneg_left (integral_tanh_feature_tail_le L hL N)
    (show 0 ≤ 1/Real.pi by positivity)
  calc
    _ ≤ (1/Real.pi)*(L*(Real.tanh L ^ N)^2) := hb.trans hi
    _ = _ := by ring

theorem tendsto_whFeatureSection_geometric_bound (L : ℝ) :
    Tendsto (fun N => (L/Real.pi)*(Real.tanh L ^ N)^2) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (Real.abs_tanh_lt_one L)).pow 2
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using ht.const_mul (L/Real.pi)

end KacLimitSet2611
