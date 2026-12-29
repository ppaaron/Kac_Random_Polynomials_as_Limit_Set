import KacLimitSet2611.GaussianRestartError
import KacLimitSet2611.SechFeatureDeriv

set_option autoImplicit false

/-! Quantitative geometry of x = -log(tanh u), uniformly for u >= 1. -/

open Set

namespace KacFiniteMomentLimitSet

noncomputable def sparseLogCoordinate (u : ℝ) : ℝ := -Real.log (Real.tanh u)

theorem tanh_positive_of_positive {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  simpa only [Real.tanh_zero] using KacLimitSet2611.real_tanh_strictMono hu

theorem sparseLogCoordinate_pos {u : ℝ} (hu : 0 < u) : 0 < sparseLogCoordinate u := by
  have h := Real.log_lt_log (tanh_positive_of_positive hu) (Real.tanh_lt_one u)
  rw [Real.log_one] at h
  exact neg_pos.mpr h

theorem sparseLogCoordinate_strictAnti : StrictAntiOn sparseLogCoordinate (Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  exact neg_lt_neg (Real.log_lt_log (tanh_positive_of_positive hu) (KacLimitSet2611.real_tanh_strictMono huv))

theorem sparseLogCoordinate_continuousOn {u v : ℝ} (hu : 0 < u) :
    ContinuousOn sparseLogCoordinate (Icc u v) := by
  have htanh : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    (fun x => (KacLimitSet2611.hasDerivAt_tanh_reciprocal x).continuousAt)
  exact (htanh.continuousOn.log
    (fun x hx => (tanh_positive_of_positive (hu.trans_le hx.1)).ne')).neg

theorem one_sub_tanh_le_twice_exp (u : ℝ) : 1 - Real.tanh u ≤ 2 * Real.exp (-2 * u) := by
  rw [Real.tanh_eq, sub_div' (by positivity), mul_comm (2 : ℝ)]
  have hpos : 0 < Real.exp u + Real.exp (-u) := by positivity
  apply (div_le_iff₀ hpos).mpr
  have he : Real.exp (-2 * u) * Real.exp u = Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith only [he, mul_nonneg (Real.exp_pos (-2 * u)).le (Real.exp_pos (-u)).le]

theorem exp_neg_two_le_quarter {u : ℝ} (hu : 1 ≤ u) : Real.exp (-2 * u) ≤ 1 / 4 := by
  have hExp : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hExp2 : 4 ≤ Real.exp (2 * u) := by
    rw [show 2 * u = u + u by ring, Real.exp_add]
    nlinarith
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
  simpa only [one_div] using
    (inv_le_inv₀ (Real.exp_pos (2 * u)) (by norm_num : (0 : ℝ) < 4)).mpr hExp2

theorem sparseLogCoordinate_scale_bounds {u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-2 * u) ≤ sparseLogCoordinate u ∧
      sparseLogCoordinate u ≤ 4 * Real.exp (-2 * u) ∧ sparseLogCoordinate u ≤ 1 := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have ht : 0 < Real.tanh u := tanh_positive_of_positive hu₀
  have ht₁ : Real.tanh u < 1 := Real.tanh_lt_one u
  have hUpper := one_sub_tanh_le_twice_exp u
  have hQuarter := exp_neg_two_le_quarter hu
  have hHalf : (1 / 2 : ℝ) ≤ Real.tanh u := by linarith
  have hLower : Real.exp (-2 * u) ≤ 1 - Real.tanh u := by
    have h := KacLimitSet2611.abs_tanh_le_one_sub_exp
      (t := u) (T := u) (by rw [abs_of_nonneg hu₀.le])
    rw [abs_of_pos ht] at h
    linarith
  have hLogUpper := Real.log_le_sub_one_of_pos ht
  have hLogLower := Real.one_sub_inv_le_log_of_pos ht
  have hInv : (Real.tanh u)⁻¹ - 1 ≤ 2 * (1 - Real.tanh u) := by
    have he : (Real.tanh u)⁻¹ - 1 = (1 - Real.tanh u) / Real.tanh u := by
      field_simp [ht.ne']
      <;> ring
    rw [he]
    apply (div_le_iff₀ ht).mpr
    have h := mul_nonneg (sub_nonneg.mpr ht₁.le) (show 0 ≤ 2 * Real.tanh u - 1 by linarith)
    nlinarith
  dsimp only [sparseLogCoordinate]
  constructor
  · linarith
  constructor <;> linarith

theorem sparseLogCoordinate_length_comparison {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    2 * (v - u) ≤ Real.log 4 + Real.log (sparseLogCoordinate u / sparseLogCoordinate v) := by
  have hU := sparseLogCoordinate_scale_bounds hu
  have hV := sparseLogCoordinate_scale_bounds hv
  have hpU := sparseLogCoordinate_pos (zero_lt_one.trans_le hu)
  have hpV := sparseLogCoordinate_pos (zero_lt_one.trans_le hv)
  have hL := Real.log_le_log (Real.exp_pos (-2 * u)) hU.1
  rw [Real.log_exp] at hL
  have hR := Real.log_le_log hpV hV.2.1
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hR
  rw [Real.log_div hpU.ne' hpV.ne']
  linarith

end KacFiniteMomentLimitSet
