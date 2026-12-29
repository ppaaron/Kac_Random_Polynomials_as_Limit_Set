import KacChapterSeven.EarlyEnvelope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem slow_log {L h : ℝ} (hL : 30 ≤ L) (hh : 2048*(L+1)^2 ≤ h) :
    (1+Real.log h/2)*(L+1) ≤ h/32 ∧ (L+1)/2 ≤ h/32 := by
  have ha : 0 < 32*(L+1) := by linarith
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hu := Real.log_le_sub_one_of_pos (div_pos h₀ ha)
  rw [Real.log_div h₀.ne' ha.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hu ha.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ha.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos ha) ha.le
  constructor <;> nlinarith

def logShift (t h : ℝ) (j : ℕ) := |Real.log (t*((j:ℝ)+1)/h)|

theorem shifted_scale {m b : Path} {L h t : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hh : 2048*(L+1)^2 ≤ h) (ht : 0 < t) (j : ℕ) :
    scaleSD m b ((j:ℝ)+1) ≤ scaleSD m b t⁻¹ * Real.exp (h/32*(1+logShift t h j)) := by
  have hm := all_scales hp (by linarith)
  have hs := scaleSD_pos hm b t⁻¹
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hd : 0 ≤ logShift t h j := abs_nonneg _
  rcases le_total ((j:ℝ)+1) t⁻¹ with hj | hj
  · exact (scaleSD_mono hp hL hj).trans (le_mul_of_one_le_right hs.le (Real.one_le_exp (by positivity)))
  apply (scaleSD_growth hp hL (inv_pos.mpr ht) hj).trans
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [Real.exp_le_exp,Real.log_inv]
  have he : Real.log t+Real.log ((j:ℝ)+1)-Real.log h ≤ logShift t h j := by
    unfold logShift
    rw [Real.log_div (by positivity) h₀.ne',Real.log_mul ht.ne' (by positivity)]
    exact le_abs_self _
  obtain ⟨h₁,h₂⟩ := slow_log hL hh
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hd,
    mul_le_mul_of_nonneg_right he (show 0 ≤ L+1 by linarith)]

theorem early_absorb {B T h : ℝ} (hb : 0 < B) (ht : 0 < T)
    (hc : 64*Real.log (256*B) ≤ h) (hl : 32*Real.log T ≤ h) :
    4*(h+1)*Real.exp (-3*h/32)*(B*T) ≤ Real.exp (-h/32) := by
  have h₁ : h+1 ≤ 64*Real.exp (h/64) := by linarith [Real.add_one_le_exp (h/64)]
  have h₂ : B ≤ Real.exp (h/64)/256 := by
    have : 256*B ≤ Real.exp (h/64) := (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
    linarith
  have h₃ : T ≤ Real.exp (h/32) := (Real.log_le_iff_le_exp ht).mp (by linarith)
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) (Real.exp_pos _).le)
    (mul_le_mul h₂ h₃ ht.le (by positivity)) (by positivity) (by positivity)).trans
  exact le_of_eq (by
    rw [show 4*(64*Real.exp (h/64))*Real.exp (-3*h/32)*(Real.exp (h/64)/256*Real.exp (h/32)) =
      Real.exp (h/64)*Real.exp (-3*h/32)*Real.exp (h/64)*Real.exp (h/32) by ring,
      ←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1
    ring)

end KacChapterSeven
