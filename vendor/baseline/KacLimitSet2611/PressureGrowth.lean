import KacLimitSet2611.PressureNormalization
import KacLimitSet2611.PressureUpper

/-! A quadratic lower bound for the concrete pressure, and consequently a
finite Legendre transform for every real level. -/

open MeasureTheory Set
open scoped ENNReal

namespace KacLimitSet2611

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

theorem kacPressureIntegrand_lower (θ t : ℝ) :
    2*θ - |Real.pi*t/2| ≤ kacPressureIntegrand θ t := by
  have hw := kacSpectralWeight_le_one t
  have hcosh := cosh_le_exp_abs (Real.pi*t/2)
  have hweight : Real.exp (-|Real.pi*t/2|) ≤ kacSpectralWeight t := by
    rw [Real.exp_neg, kacSpectralWeight]
    exact inv_anti₀ (Real.cosh_pos _) hcosh
  apply (Real.le_log_iff_exp_le (kacPressure_denominator_pos θ t)).mpr
  have hm := mul_le_mul_of_nonneg_left hweight (Real.exp_pos (2*θ)).le
  rw [← Real.exp_add] at hm
  rw [sub_eq_add_neg]
  nlinarith

theorem kacPressureIntegrand_ge_on_interval {θ : ℝ}
    {t : ℝ} (ht : t ∈ Icc (-(2*θ/Real.pi)) (2*θ/Real.pi)) :
    θ ≤ kacPressureIntegrand θ t := by
  have hpi := Real.pi_pos
  have ht' : |t| ≤ 2*θ/Real.pi := abs_le.mpr ht
  have hx : |Real.pi*t/2| ≤ θ := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hm := (le_div_iff₀ hpi).mp ht'
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    nlinarith
  have hl := kacPressureIntegrand_lower θ t
  linarith

theorem kacPressure_quadratic_lower {θ : ℝ} (hθ : 0 ≤ θ) :
    θ^2 / Real.pi^2 ≤ kacPressure θ := by
  let r := 2*θ/Real.pi
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hi := integrable_kacPressureIntegrand hθ
  have hlo : θ * (2*r) ≤ ∫ t in Icc (-r) r, kacPressureIntegrand θ t := by
    have h := integral_mono_ae (integrableOn_const (μ := volume) (s := Icc (-r) r) (C := θ)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hi.integrableOn
      ((ae_restrict_mem measurableSet_Icc).mono
        (fun t ht => kacPressureIntegrand_ge_on_interval ht))
    have hv : volume.real (Icc (-r) r) = 2*r := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    simpa only [setIntegral_const, hv, smul_eq_mul, mul_comm] using h
  have htotal : (∫ t in Icc (-r) r, kacPressureIntegrand θ t) ≤
      ∫ t, kacPressureIntegrand θ t :=
    setIntegral_le_integral hi (ae_of_all _ (kacPressureIntegrand_nonneg hθ))
  have hm := mul_le_mul_of_nonneg_left (hlo.trans htotal)
    (show 0 ≤ 1/(4*Real.pi) by positivity)
  change θ^2/Real.pi^2 ≤ (1/(4*Real.pi)) * ∫ t, kacPressureIntegrand θ t
  convert hm using 1 <;> dsimp [r] <;> ring

theorem kacTiltRate_le_quadratic {a θ : ℝ} (hθ : 0 ≤ θ) :
    a*θ-kacPressure θ ≤ a^2*Real.pi^2/4 := by
  have hl := kacPressure_quadratic_lower hθ
  have hpi2 : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have hs := sq_nonneg (θ-a*Real.pi^2/2)
  have hquot : a*θ - θ^2/Real.pi^2 ≤ a^2*Real.pi^2/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    nlinarith [div_mul_cancel₀ (θ^2) hpi2.ne']
  linarith

theorem kacUpperRate_le_quadratic (a : ℝ) :
    kacUpperRate a ≤ ENNReal.ofReal (a^2*Real.pi^2/4) := by
  apply iSup_le
  intro θ
  apply iSup_le
  intro hθ
  exact ENNReal.ofReal_le_ofReal (kacTiltRate_le_quadratic hθ)

theorem kacUpperRate_ne_top (a : ℝ) : kacUpperRate a ≠ ⊤ :=
  ne_of_lt ((kacUpperRate_le_quadratic a).trans_lt ENNReal.ofReal_lt_top)

end KacLimitSet2611
