import KacChapterSeven.ExpBounds
import KacChapterSeven.PressureFormula
import KacLimitSet2611.PressureCritical

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem cosh_bound {v a b : ℝ} (ha : 0 < a) (h : a ≤ Real.exp v ∧ Real.exp v ≤ b) :
    (a + b⁻¹) / 2 ≤ Real.cosh v ∧ Real.cosh v ≤ (b + a⁻¹)/2 := by
  rw [Real.cosh_eq, Real.exp_neg]
  exact ⟨div_le_div_of_nonneg_right (add_le_add h.1 (inv_anti₀ (Real.exp_pos _) h.2)) (by norm_num),
    div_le_div_of_nonneg_right (add_le_add h.2 (inv_anti₀ ha h.1)) (by norm_num)⟩

theorem pressure_ge_v {u v : ℝ} (hv : 0 < v) (h : Real.cosh v ≤ Real.exp (2*u)-1) :
    1/8 + v^2 / (2*π^2) ≤ kacPressure u := by
  have hh := (Real.one_lt_cosh.mpr hv.ne').trans_le h
  let w := Real.arcosh (Real.exp (2*u)-1)
  have hw : 0 < w := Real.arcosh_pos hh
  have he : Real.exp (2*u)-1 = Real.cosh w := (Real.cosh_arcosh hh.le).symm
  have hvw := Real.cosh_le_cosh.mp (h.trans_eq he)
  rw [abs_of_pos hv,abs_of_pos hw] at hvw
  rw [pressure_formula hw he]
  gcongr

theorem pressure_le_v {u v : ℝ} (hu : 1 < Real.exp (2*u)-1)
    (hv : 0 < v) (h : Real.exp (2*u)-1 ≤ Real.cosh v) :
    kacPressure u ≤ 1/8 + v^2 / (2*π^2) := by
  let w := Real.arcosh (Real.exp (2*u)-1)
  have hw : 0 < w := Real.arcosh_pos hu
  have he : Real.exp (2*u)-1 = Real.cosh w := (Real.cosh_arcosh hu.le).symm
  have hvw := Real.cosh_le_cosh.mp (le_trans he.symm.le h)
  rw [abs_of_pos hv,abs_of_pos hw] at hvw
  rw [pressure_formula hw he]
  gcongr

theorem pi_sq_bracket : 9.8696043 ≤ π^2 ∧ π^2 ≤ 9.8696045 := by
  have hlo := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  have hhi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  constructor <;> linarith

theorem p233 : 1.57156 ≤ kacPressure 2.33 := by
  refine le_trans ?_ (pressure_ge_v (by norm_num : (0:ℝ) < 5.3436) ?_)
  · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [pi_sq_bracket.2]
  · rw [show (2:ℝ)*2.33 = 4.66 by norm_num]
    linarith only [exp_cert_0.1,(cosh_bound (by norm_num) exp_cert_3).2]

theorem p2357 : kacPressure 2.357 ≤ 1.6012335 := by
  refine le_trans (pressure_le_v ?_ (by norm_num : (0:ℝ) < 5.398118) ?_) ?_
  · rw [show (2:ℝ)*2.357 = 4.714 by norm_num]; linarith only [exp_cert_1.1]
  · rw [show (2:ℝ)*2.357 = 4.714 by norm_num]
    linarith only [exp_cert_1.2,(cosh_bound (by norm_num) exp_cert_4).1]
  · rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [pi_sq_bracket.1]

theorem p236 : 1.6045457 ≤ kacPressure 2.36 ∧ kacPressure 2.36 ≤ 1.60457 := by
  have he : (2:ℝ)*2.36 = 4.72 := by norm_num
  constructor
  · refine le_trans ?_ (pressure_ge_v (by norm_num : (0:ℝ) < 5.404171) ?_)
    · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      linarith only [pi_sq_bracket.2]
    · rw [he]
      linarith only [exp_cert_2.1,(cosh_bound (by norm_num) exp_cert_5).2]
  · refine le_trans (pressure_le_v ?_ (by norm_num : (0:ℝ) < 5.4042) ?_) ?_
    · rw [he]; linarith only [exp_cert_2.1]
    · rw [he]
      linarith only [exp_cert_2.2,(cosh_bound (by norm_num) exp_cert_6).1]
    · rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
      linarith only [pi_sq_bracket.1]

theorem cost_bracket : kacTiltCost 2.33 < 1 ∧ 1.001 < kacTiltCost 2.36 := by
  constructor
  · have h := tilt_maximizes_kacRate (by norm_num : (0:ℝ) ≤ 2.33)
      (by norm_num : (0:ℝ) ≤ 2.357) rfl
    unfold kacTiltCost
    linarith only [h,p233,p2357]
  · have h := tilt_maximizes_kacRate (by norm_num : (0:ℝ) ≤ 2.36)
      (by norm_num : (0:ℝ) ≤ 2.357) rfl
    unfold kacTiltCost
    linarith only [h,p236.1,p236.2,p2357]

end KacChapterSeven
