import KacChapterSeven.ScoreProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def clockCap (z y : ℝ) := if y ≤ z then (1:ℝ) else markAmplitude z y

theorem clockCap_meas (z : ℝ) : Measurable (clockCap z) := by
  unfold clockCap markAmplitude
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

theorem clockCap_bounds {z y : ℝ} (hz : 0 < z) : 0 ≤ clockCap z y ∧ clockCap z y ≤ 1 := by
  unfold clockCap
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · rename_i h
    exact ⟨(markAmplitude_pos hz (hz.trans (not_le.mp h))).le,ratio_le_one 3999 hz.le (not_le.mp h)⟩

theorem cap_integral {z : ℝ} (hz : 0 < z) :
    Integrable (clockCap z) markExp ∧ (∫ x, clockCap z x ∂markExp) ≤ 2*z := by
  have hi : Integrable (clockCap z) markExp := by
    apply (integrable_const (1:ℝ)).mono' (clockCap_meas z).aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (clockCap_bounds hz).1]
      exact (clockCap_bounds hz).2)
  refine ⟨hi,?_⟩
  let f := (Iic z).indicator (1 : ℝ → ℝ)
  have hf : Integrable f markExp := (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have h := ratio_cap (by decide : 0 < 3999) hz zero_le_one
    (fun x => clockCap z x - f x) (by
      intro y _
      dsimp only
      by_cases h : y ≤ z
      · left
        rw [clockCap,if_pos h]
        unfold f
        rw [indicator_of_mem (mem_Iic.mpr h),Pi.one_apply,sub_self]
      · have hy := not_le.mp h
        right
        refine ⟨hy,by rw [sub_self]; exact ratio_nonneg _ hz.le (hz.trans hy).le,?_⟩
        rw [clockCap,if_neg h]
        unfold f
        rw [indicator_of_notMem (show y ∉ Iic z from h),sub_zero]
        rfl)
  rw [integral_sub hi hf] at h
  have he : (∫ x, f x ∂markExp) ≤ z := by
    unfold f
    rw [integral_indicator_one measurableSet_Iic,←compl_Ioi,measureReal_compl measurableSet_Ioi,
      probReal_univ,markExp_tail hz.le]
    linarith only [Real.add_one_le_exp (-z)]
  have h' := h.trans (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)))
  push_cast at h'
  linarith only [he,h',hz]

theorem clockCap_uncap {w t y : ℝ} (ht : 0 < t) (h : clockCap (w*t^alpha) y < 1) :
    t*markAmplitude w y = clockCap (w*t^alpha) y := by
  have he : (t^alpha)^(3999+1) = t := by
    rw [show alpha = ((↑(3999+1:ℕ):ℝ))⁻¹ by norm_num [alpha]]
    exact Real.rpow_inv_natCast_pow ht.le (by decide)
  unfold clockCap at *
  split_ifs at h ⊢
  · exact (lt_irrefl _ h).elim
  · unfold markAmplitude
    rw [mul_div_right_comm,mul_pow,he,mul_comm]

end KacChapterSeven
