import KacLimitSet2611.PressureDerivative

/-! Strict convexity of the actual pressure, from a second justified
differentiation under the integral. This is independent of the stochastic
Fredholm/zero-process representation. -/

open MeasureTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacPressureCurvature (θ t : ℝ) : ℝ :=
  4 * Real.exp (2*θ) * kacSpectralWeight t * (1-kacSpectralWeight t) /
    (1 + (Real.exp (2*θ)-1)*kacSpectralWeight t)^2

theorem kacPressureCurvature_nonneg (θ t : ℝ) : 0 ≤ kacPressureCurvature θ t := by
  have hw := (kacSpectralWeight_pos t).le
  unfold kacPressureCurvature
  exact div_nonneg (mul_nonneg (by positivity : 0 ≤ 4*Real.exp (2*θ)*kacSpectralWeight t)
    (sub_nonneg.mpr (kacSpectralWeight_le_one t))) (sq_nonneg _)

theorem continuous_kacPressureCurvature (θ : ℝ) : Continuous (kacPressureCurvature θ) := by
  unfold kacPressureCurvature
  exact ((continuous_const.mul continuous_kacSpectralWeight).mul
    (continuous_const.sub continuous_kacSpectralWeight)).div
    ((continuous_const.add (continuous_const.mul continuous_kacSpectralWeight)).pow 2)
    (fun t => pow_ne_zero _ (kacPressure_denominator_pos θ t).ne')

theorem hasDerivAt_kacPressureDensity (θ t : ℝ) :
    HasDerivAt (fun s => kacPressureDensity s t) (kacPressureCurvature θ t) θ := by
  have he := ((hasDerivAt_id θ).const_mul 2).exp
  have hn := (he.const_mul 2).mul_const (kacSpectralWeight t)
  have hd := ((he.sub_const 1).mul_const (kacSpectralWeight t)).const_add 1
  have hh := hn.div hd (kacPressure_denominator_pos θ t).ne'
  convert hh using 1
  dsimp only [kacPressureCurvature, id_eq]
  ring

theorem kacPressureCurvature_bound {s θ : ℝ} (hs : 0 ≤ s) (hsθ : s ≤ θ+1) (t : ℝ) :
    ‖kacPressureCurvature s t‖ ≤ (4*Real.exp (2*(θ+1)))*kacSpectralWeight t := by
  have hw0 := (kacSpectralWeight_pos t).le
  have hw := kacSpectralWeight_le_one t
  have he0 : 1 ≤ Real.exp (2*s) := Real.one_le_exp (by linarith)
  have hehi : Real.exp (2*s) ≤ Real.exp (2*(θ+1)) := Real.exp_le_exp.mpr (by linarith)
  have hd : 1 ≤ 1+(Real.exp (2*s)-1)*kacSpectralWeight t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he0) hw0]
  have hd2 : 1 ≤ (1+(Real.exp (2*s)-1)*kacSpectralWeight t)^2 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (kacPressureCurvature_nonneg s t)]
  unfold kacPressureCurvature
  have hnum : 4*Real.exp (2*s)*kacSpectralWeight t*(1-kacSpectralWeight t) ≤
      4*Real.exp (2*(θ+1))*kacSpectralWeight t := by
    have h1 := mul_le_mul_of_nonneg_right hehi hw0
    have h2 := mul_le_mul_of_nonneg_left (show 1-kacSpectralWeight t ≤ 1 by linarith)
      (show 0 ≤ 4*Real.exp (2*s)*kacSpectralWeight t by positivity)
    nlinarith
  exact (div_le_self (mul_nonneg (by positivity)
    (sub_nonneg.mpr hw)) hd2).trans hnum

theorem hasDerivAt_pressureSlope {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun s => (1/(4*Real.pi))*∫ t : ℝ, kacPressureDensity s t)
      ((1/(4*Real.pi))*∫ t : ℝ, kacPressureCurvature θ t) θ := by
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kacPressureDensity) (F' := kacPressureCurvature)
    (s := Ioo 0 (θ+1)) (bound := fun t => 4*Real.exp (2*(θ+1))*kacSpectralWeight t)
    (Ioo_mem_nhds hθ (by linarith))
    (Eventually.of_forall (fun s => (continuous_kacPressureDensity s).aestronglyMeasurable))
    (integrable_kacPressureDensity θ)
    (continuous_kacPressureCurvature θ).aestronglyMeasurable
    (ae_of_all _ (fun t s hs => kacPressureCurvature_bound hs.1.le hs.2.le t))
    (integrable_kacSpectralWeight.const_mul _)
    (ae_of_all _ (fun t s _ => hasDerivAt_kacPressureDensity s t))
  exact hh.2.const_mul _

theorem deriv2_kacPressure {θ : ℝ} (hθ : 0 < θ) :
    deriv (deriv kacPressure) θ = (1/(4*Real.pi))*∫ t : ℝ, kacPressureCurvature θ t := by
  have he : deriv kacPressure =ᶠ[𝓝 θ]
      (fun s => (1/(4*Real.pi))*∫ t : ℝ, kacPressureDensity s t) := by
    filter_upwards [eventually_gt_nhds hθ] with s hs
    exact deriv_kacPressure hs.le
  exact (he.deriv_eq).trans (hasDerivAt_pressureSlope hθ).deriv

theorem kacPressureCurvature_pos {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    0 < kacPressureCurvature θ t := by
  have hcosh : 1 < Real.cosh (Real.pi*t/2) := Real.one_lt_cosh.mpr (by
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero ht) (by norm_num))
  have hw : kacSpectralWeight t < 1 := by
    exact inv_lt_one_of_one_lt₀ hcosh
  unfold kacPressureCurvature
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (kacSpectralWeight_pos t)) (sub_pos.mpr hw))
    (sq_pos_of_pos (kacPressure_denominator_pos θ t))

theorem integral_kacPressureCurvature_pos {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < ∫ t : ℝ, kacPressureCurvature θ t := by
  have hi : Integrable (kacPressureCurvature θ) := by
    apply (integrable_kacSpectralWeight.const_mul (4*Real.exp (2*(θ+1)))).mono'
      (continuous_kacPressureCurvature θ).aestronglyMeasurable
    exact ae_of_all _ (fun t => kacPressureCurvature_bound hθ (by linarith) t)
  apply (integral_pos_iff_support_of_nonneg (kacPressureCurvature_nonneg θ) hi).mpr
  have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support (kacPressureCurvature θ) := by
    intro t ht
    exact (kacPressureCurvature_pos (by linarith [ht.1]) θ).ne'
  have hv : 0 < volume (Ioo (1 : ℝ) 2) := by simp
  exact hv.trans_le (measure_mono hsub)

theorem strictConvexOn_kacPressure : StrictConvexOn ℝ (Ici 0) kacPressure := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici 0) continuousOn_kacPressure
  intro θ hθ
  have hp : 0 < θ := by simpa only [interior_Ici, mem_Ioi] using hθ
  change 0 < deriv (deriv kacPressure) θ
  rw [deriv2_kacPressure hp]
  exact mul_pos (by positivity) (integral_kacPressureCurvature_pos hp.le)

end KacLimitSet2611
