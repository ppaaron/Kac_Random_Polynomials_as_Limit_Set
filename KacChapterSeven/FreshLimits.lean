import KacChapterSeven.FreshVariables

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def jetFloor (L γ T : ℝ) := 16*(L+1)*Real.log T/γ

theorem fresh_conditions {m b : Path} {L T t : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (ht : 0 < t) (hT : 3 ≤ T) (hx : T^12 ≤ t⁻¹) :
    0 < |b (freshLayer m T t⁻¹)| ∧ 0 < freshWidth m b T t⁻¹ ∧
    0 < freshProb m T t⁻¹ ∧ freshProb m T t⁻¹ ≤ 1 ∧ t/freshProb m T t⁻¹ ≤ 1/T^6 := by
  let i := freshLayer m T t⁻¹
  have hm := all_scales hp (by linarith)
  have hi : 0 < m i := by linarith [hm i]
  have hb : 0 < |b i| := lt_of_lt_of_le
    (mul_pos (prefixSD_pos hm b i) (Real.sqrt_pos.mpr hi)) (amplitude_comparison hp hL i).1
  have hs := scaleSD_pos hm b t⁻¹
  refine ⟨hb,div_pos (div_pos hb (by norm_num)) hs,one_div_pos.mpr hi,?_,?_⟩
  · change 1/m i ≤ 1
    rw [div_le_iff₀ hi]
    linarith only [hm i]
  · have h : m i ≤ t⁻¹/T^6 := fresh_scale hp hL hT hx
    change t/(1/m i) ≤ _
    field_simp at h ⊢
    linarith only [h]

theorem fresh_loss_limit {m b : Path} {L T x γ h : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) (hT : 3 ≤ T) (hx : T^12 ≤ x)
    (hh : jetFloor L γ T ≤ h) :
    1 ≤ 8 * (freshWidth m b T x * √(freshProb m T x)) * Real.exp (γ*h/4) := by
  have hs := scaleSD_pos (all_scales hp (by linarith)) b x
  unfold jetFloor at hh
  rw [div_le_iff₀ hγ] at hh
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have h₀ : freshLoss L T ≤ Real.exp (γ*h/4) := Real.exp_le_exp.mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L+1 by linarith)])
  have h' := (fresh_amplitude hp hL hT hx).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  apply le_of_mul_le_mul_right _ hs
  rw [one_mul]
  apply h'.trans
  unfold freshWidth freshProb
  exact le_of_eq (by field_simp; ring)

end KacChapterSeven
