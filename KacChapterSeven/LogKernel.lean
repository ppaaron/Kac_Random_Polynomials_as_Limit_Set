import KacLimitSet2611.PressureKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def soft (t : ℝ) := Real.log (1 + Real.exp (-|t|))
def seriesTerm (n : ℕ) (x : ℝ) := Real.exp (-|x|)^(n+1) / ((n:ℝ)+1)
def logKernel (x : ℝ) := -Real.log (1 - Real.exp (-|x|))

theorem exp_abs_integral {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, Real.exp (-|c*t|)) = 2 / c := by
  rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) (integrable_exp_neg_abs_mul hc), compl_Iic]
  have hleft : (∫ t in Iic (0:ℝ), Real.exp (-|c*t|)) = ∫ t in Iic (0:ℝ), Real.exp (c*t) := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le ht), neg_neg]
  have hright : (∫ t in Ioi (0:ℝ), Real.exp (-|c*t|)) = ∫ t in Ioi (0:ℝ), Real.exp (-c*t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_nonneg (mul_nonneg hc.le (le_of_lt ht)), neg_mul]
  rw [hleft, hright, integral_exp_mul_Iic hc, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
  simp
  ring

theorem seriesTerm_integral (n : ℕ) :
    (∫ x, seriesTerm n x) = 2 * (1 / (((n+1:ℕ):ℝ)^2)) := by
  have he (x : ℝ) : Real.exp (-|x|)^(n+1) = Real.exp (-|((n:ℝ)+1)*x|) := by
    rw [← Real.exp_nat_mul,abs_mul,abs_of_pos (show 0 < (n:ℝ)+1 by positivity),mul_neg]
    push_cast
    rfl
  unfold seriesTerm
  simp_rw [he]
  rw [integral_div,exp_abs_integral (by positivity)]
  push_cast
  field_simp

theorem logKernel_integral : (∫ x, logKernel x) = π^2/3 := by
  have hsum : HasSum (fun n => ∫ x, seriesTerm n x) (π^2/3) := by
    simp_rw [seriesTerm_integral]
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    norm_num at h
    convert h.mul_left 2 using 1
    · simp
    · ring
  have hi (n) : Integrable (seriesTerm n) := by
    apply Integrable.of_integral_ne_zero
    rw [seriesTerm_integral]
    positivity
  have hs : Summable (fun n => ∫ x, ‖seriesTerm n x‖) := by
    have hn (n x) : 0 ≤ seriesTerm n x := by unfold seriesTerm; positivity
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _ _)] using hsum.summable
  rw [← hsum.tsum_eq,integral_tsum_of_summable_integral_norm hi hs]
  apply integral_congr_ae
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  have he : |Real.exp (-|x|)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (abs_pos.mpr hx)
  exact (Real.hasSum_pow_div_log_of_abs_lt_one he).tsum_eq.symm

theorem soft_integral : (∫ x, soft x) = π^2/6 := by
  have hi : Integrable logKernel := Integrable.of_integral_ne_zero
    (by rw [logKernel_integral]; positivity)
  have hj : Integrable (fun x : ℝ => logKernel (2*x)) := Integrable.of_integral_ne_zero
    (by rw [Measure.integral_comp_mul_left,logKernel_integral,smul_eq_mul]; positivity)
  have he : soft =ᶠ[ae (volume : Measure ℝ)] fun x => logKernel x - logKernel (2*x) := by
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    have hx' : 0 < 1 - Real.exp (-|x|) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hx)))
    unfold soft logKernel
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
      show -(2 * |x|) = -|x| + -|x| by ring, Real.exp_add,
      show 1 - Real.exp (-|x|)*Real.exp (-|x|) =
        (1-Real.exp (-|x|))*(1+Real.exp (-|x|)) by ring,
      Real.log_mul hx'.ne' (by positivity)]
    ring
  rw [integral_congr_ae he, integral_sub hi hj, Measure.integral_comp_mul_left, logKernel_integral,
    smul_eq_mul,abs_of_pos (by positivity)]
  ring

end KacChapterSeven
