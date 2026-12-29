import KacLimitSet2611.GaussianDegreeProcess
import KacLimitSet2611.GaussianZeroUpperIdentity

/-! Transfer of the stationary count pressure to the full bilateral Gaussian
degree family and the exterior windows in Theorem 2.1. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem gaussianDegreeIntervalZeroCount_identDistrib_length (n : ℤ) {a b : ℝ} (hab : a < b) :
    IdentDistrib (fun ω => (gaussianDegreeIntervalZeroCount n a b ω : ℝ))
      (gaussianZeroCount (b-a)) gaussianBilateralMeasure gaussianCoefficientMeasure := by
  let f : ℕ → ℝ := fun x => x
  have hf : Measurable f := Measurable.of_discrete
  refine ⟨(hf.comp (measurable_gaussianDegreeIntervalZeroCount n a b)).aemeasurable,
    (measurable_gaussianZeroCount (b-a)).aemeasurable, ?_⟩
  have he := congrArg (Measure.map f) (gaussianDegreeIntervalZeroCount_map_eq_length n hab)
  rw [Measure.map_map hf (measurable_gaussianDegreeIntervalZeroCount n a b),
    Measure.map_map hf (measurable_gaussianIntervalZeroCount 0 (b-a))] at he
  exact he

theorem integrable_exp_gaussianDegreeIntervalZeroCount (n : ℤ) {a b : ℝ}
    (hab : a < b) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * (gaussianDegreeIntervalZeroCount n a b ω : ℝ)))
      gaussianBilateralMeasure := by
  have h := gaussianDegreeIntervalZeroCount_identDistrib_length n hab
  have hf : Measurable (fun x : ℝ => Real.exp (θ*x)) := (measurable_const.mul measurable_id).exp
  exact (h.comp hf).integrable_iff.mpr (integrable_exp_gaussianZeroCount (b-a) θ)

theorem tendsto_bilateral_window_length_atTop {b : ℕ → ℝ}
    (hb : Tendsto (fun n => (2*b n)/Real.log n) atTop (𝓝 1)) :
    Tendsto (fun n => 2*b n) atTop atTop := by
  have he : ∀ᶠ n : ℕ in atTop, (1/2:ℝ)*Real.log n ≤ 2*b n := by
    filter_upwards [(tendsto_order.mp hb).1 (1/2) (by norm_num), eventually_ge_atTop 2] with n hn hn2
    have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact ((lt_div_iff₀ hp).mp hn).le
  exact tendsto_atTop_mono' atTop he (tendsto_log_nat_atTop.const_mul_atTop (by norm_num))

theorem eventually_gaussianDegreeInterval_cgf_log_bound_of_pressure
    {b : ℕ → ℝ} (hb : Tendsto (fun n => (2*b n)/Real.log n) atTop (𝓝 1))
    (θ ε : ℝ) (hε : 0 < ε)
    (hpressure : ∀ᶠ L in atTop,
      cgf (gaussianZeroCount L) gaussianCoefficientMeasure θ / L < kacPressure θ+ε) :
    ∀ᶠ n : ℕ in atTop,
      cgf (fun ω => (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω : ℝ))
        gaussianBilateralMeasure θ ≤ (kacPressure θ+2*ε)*Real.log n := by
  have hL := tendsto_bilateral_window_length_atTop hb
  have hu := hL.eventually hpressure
  have hsc : Tendsto (fun n => (kacPressure θ+ε)*(2*b n/Real.log n)) atTop (𝓝 (kacPressure θ+ε)) := by
    simpa only [mul_one] using hb.const_mul (kacPressure θ+ε)
  have hv := (tendsto_order.mp hsc).2 (kacPressure θ+2*ε) (by linarith)
  filter_upwards [hu, hv, hL.eventually (eventually_gt_atTop 0), eventually_ge_atTop 2]
    with n hnu hnv hnb hn2
  have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hab : -b n < b n := by linarith
  have h := gaussianDegreeIntervalZeroCount_identDistrib_length n hab
  have he : b n - -b n = 2*b n := by ring
  have hc : cgf (fun ω => (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω : ℝ))
      gaussianBilateralMeasure θ = cgf (gaussianZeroCount (2*b n)) gaussianCoefficientMeasure θ := by
    rw [cgf, mgf_congr_identDistrib h, he, cgf]
  rw [hc]
  have h1 := (div_lt_iff₀ hnb).mp hnu
  have h2 : (kacPressure θ+ε)*(2*b n) < (kacPressure θ+2*ε)*Real.log n := by
    apply (div_lt_iff₀ hp).mp
    simpa only [mul_div_assoc] using hnv
  exact (h1.trans h2).le

theorem gaussianDegreeExterior_ae_limsup_le_critical_of_pressure
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < b n)
    (hb : Tendsto (fun n => (2*b n)/Real.log n) atTop (𝓝 1))
    (hpressure : ∀ θ : ℝ, 0 < θ → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      cgf (gaussianZeroCount L) gaussianCoefficientMeasure θ / L < kacPressure θ+ε) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      limsup (fun n : ℕ => (gaussianDegreeExteriorZeroCount n (a n) (b n) ω : ℝ) / Real.log n)
        atTop ≤ kacCriticalLevel := by
  let A (k : ℕ) := kacCriticalLevel + 1/((k:ℝ)+1)
  have hA : Tendsto A atTop (𝓝 kacCriticalLevel) := by
    simpa only [A, add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add kacCriticalLevel
  apply ae_limsup_le_of_countable_envelopes hA
  · exact Eventually.of_forall (fun ω => (eventually_ge_atTop 1).mono (fun n hn =>
      div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))))
  · intro k
    have hcrit : kacCriticalLevel < A k := lt_add_of_pos_right _ (by positivity)
    obtain ⟨θ, hθ, hθgap⟩ := positive_tilt_of_one_lt_kacUpperRate (one_lt_kacUpperRate_of_critical_lt hcrit)
    let ε := (A k*θ-kacPressure θ-1)/3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hgap : 1 < A k*θ-(kacPressure θ+2*ε) := by dsimp [ε]; linarith
    have hi : ∀ᶠ n : ℕ in atTop, Integrable
        (fun ω => Real.exp (θ*(gaussianDegreeIntervalZeroCount n (-b n) (b n) ω : ℝ)))
        gaussianBilateralMeasure := hab.mono (fun n hn => integrable_exp_gaussianDegreeIntervalZeroCount n
          (by linarith [hn.1,hn.2]) θ)
    have hcgf := eventually_gaussianDegreeInterval_cgf_log_bound_of_pressure hb θ ε hε
      (hpressure θ hθ ε hε)
    have hupper := ae_eventually_lt_of_cgf_log_bound (C := 0) hθ.le hgap hi
      (by simpa only [add_zero] using hcgf)
    filter_upwards [hupper] with ω hω
    filter_upwards [hω, hab, eventually_ge_atTop 1] with n hn hwin hn1
    have he : (gaussianDegreeExteriorZeroCount n (a n) (b n) ω : ℝ) ≤
        (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω : ℝ) := by
      exact_mod_cast gaussianDegreeExteriorZeroCount_le_interval n hwin.1 hwin.2.le ω
    exact (div_le_div_of_nonneg_right he (Real.log_nonneg (by exact_mod_cast hn1))).trans hn.le

theorem gaussianDegreeExterior_ae_limsup_le_critical_of_square_identity
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < b n)
    (hb : Tendsto (fun n => (2*b n)/Real.log n) atTop (𝓝 1))
    (hid : ∀ θ : ℝ, 0 < θ → ∀ᶠ L in atTop,
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 =
        whFredholmKernelSeries L (Real.exp (2*θ)-1) *
          whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      limsup (fun n : ℕ => (gaussianDegreeExteriorZeroCount n (a n) (b n) ω : ℝ) / Real.log n)
        atTop ≤ kacCriticalLevel := by
  apply gaussianDegreeExterior_ae_limsup_le_critical_of_pressure a b hab hb
  intro θ hθ ε hε
  exact eventually_cgf_upper_of_boundary_identity gaussianZeroCount θ
    (Eventually.of_forall (fun L => integrable_exp_gaussianZeroCount L θ)) (hid θ hθ) ε hε

end KacLimitSet2611
