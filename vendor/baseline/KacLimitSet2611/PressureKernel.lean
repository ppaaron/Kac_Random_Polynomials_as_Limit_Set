import Mathlib

/-! The actual scalar symbol and pressure integral in equation (1.5).
The symbol is sech(pi*t/2), not its square. This file proves integrability
directly from exponential decay; no Fredholm identity is assumed here. -/

open MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacSpectralWeight (t : ℝ) : ℝ := (Real.cosh (Real.pi * t / 2))⁻¹

noncomputable def kacPressureIntegrand (θ t : ℝ) : ℝ :=
  Real.log (1 + (Real.exp (2*θ)-1) * kacSpectralWeight t)

noncomputable def kacPressure (θ : ℝ) : ℝ :=
  (1 / (4*Real.pi)) * ∫ t : ℝ, kacPressureIntegrand θ t

theorem kacSpectralWeight_pos (t : ℝ) : 0 < kacSpectralWeight t := by
  exact inv_pos.mpr (Real.cosh_pos _)

theorem kacSpectralWeight_le_one (t : ℝ) : kacSpectralWeight t ≤ 1 := by
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)

theorem continuous_kacSpectralWeight : Continuous kacSpectralWeight := by
  unfold kacSpectralWeight
  exact (by fun_prop : Continuous (fun t : ℝ => Real.cosh (Real.pi*t/2))).inv₀
    (fun t => (Real.cosh_pos _).ne')

theorem inv_cosh_le_exp_abs (x : ℝ) :
    (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-|x|) := by
  have h : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      nlinarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]
      nlinarith [Real.exp_pos x]
  rw [inv_eq_one_div, div_le_iff₀ (Real.cosh_pos _)]
  have he := Real.exp_pos (-|x|)
  have hmul := mul_le_mul_of_nonneg_right h he.le
  have hid : Real.exp |x| * Real.exp (-|x|) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hid] at hmul
  nlinarith

theorem integrable_exp_neg_abs_mul {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-|c*t|)) := by
  have hleft : IntegrableOn (fun t : ℝ => Real.exp (-|c*t|)) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic hc 0).congr_fun _ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le ht), neg_neg]
  have hright : IntegrableOn (fun t : ℝ => Real.exp (-|c*t|)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_nonneg (mul_nonneg hc.le (le_of_lt ht))]
    congr 1
    ring
  have hu := (integrableOn_union.mpr ⟨hleft, hright⟩)
  simpa only [Iic_union_Ioi, integrableOn_univ] using hu

theorem integrable_kacSpectralWeight : Integrable kacSpectralWeight := by
  have hi := (integrable_exp_neg_abs_mul (c := Real.pi/2) (by positivity)).const_mul 2
  apply hi.mono' continuous_kacSpectralWeight.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs, abs_of_pos (kacSpectralWeight_pos t)]
  simpa only [kacSpectralWeight, div_mul_eq_mul_div] using inv_cosh_le_exp_abs (Real.pi*t/2)

theorem kacPressureIntegrand_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    0 ≤ kacPressureIntegrand θ t := by
  apply Real.log_nonneg
  have he : 0 ≤ Real.exp (2*θ)-1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hw := (kacSpectralWeight_pos t).le
  nlinarith [mul_nonneg he hw]

theorem kacPressureIntegrand_le {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    kacPressureIntegrand θ t ≤ (Real.exp (2*θ)-1) * kacSpectralWeight t := by
  have he : 0 ≤ Real.exp (2*θ)-1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hp : 0 < 1 + (Real.exp (2*θ)-1)*kacSpectralWeight t := by
    nlinarith [mul_nonneg he (kacSpectralWeight_pos t).le]
  simpa only [kacPressureIntegrand, add_sub_cancel_left] using Real.log_le_sub_one_of_pos hp

theorem continuous_kacPressureIntegrand {θ : ℝ} (hθ : 0 ≤ θ) :
    Continuous (kacPressureIntegrand θ) := by
  apply Continuous.log
  · exact continuous_const.add (continuous_const.mul continuous_kacSpectralWeight)
  · intro t
    have he : 0 ≤ Real.exp (2*θ)-1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    have hw := mul_nonneg he (kacSpectralWeight_pos t).le
    linarith

theorem integrable_kacPressureIntegrand {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (kacPressureIntegrand θ) := by
  apply (integrable_kacSpectralWeight.const_mul (Real.exp (2*θ)-1)).mono'
    (continuous_kacPressureIntegrand hθ).aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (kacPressureIntegrand_nonneg hθ t)]
  exact kacPressureIntegrand_le hθ t

theorem kacPressure_zero : kacPressure 0 = 0 := by
  simp [kacPressure, kacPressureIntegrand]

theorem kacPressure_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ kacPressure θ := by
  apply mul_nonneg (by positivity)
  exact integral_nonneg (kacPressureIntegrand_nonneg hθ)

theorem kacPressure_mono {θ η : ℝ} (hθ : 0 ≤ θ) (hle : θ ≤ η) :
    kacPressure θ ≤ kacPressure η := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (integrable_kacPressureIntegrand hθ)
    (integrable_kacPressureIntegrand (hθ.trans hle))
  intro t
  apply Real.log_le_log
  · have he : 0 ≤ Real.exp (2*θ)-1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    nlinarith [mul_nonneg he (kacSpectralWeight_pos t).le]
  · have hexp := Real.exp_le_exp.mpr (show 2*θ ≤ 2*η by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hexp (kacSpectralWeight_pos t).le]

end KacLimitSet2611
