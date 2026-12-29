import KacChapterSeven.DampedAbel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def decayPrice (L : ℝ) := L+2+4*(L+1)^2

theorem scale_price {L t y : ℝ} (hL : 30 ≤ L) (ht : 0 < t) (hy : 0 < y) :
    (1+(Real.log y - Real.log t⁻¹)/2)*(L+1) ≤ decayPrice L-1 + t*y/16 := by
  have ha : 0 < 8*(L+1) := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos ht hy) ha)
  rw [Real.log_div (by positivity) ha.ne',Real.log_mul ht.ne' hy.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ha.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos ha) ha.le
  rw [Real.log_inv,decayPrice]
  linarith only [h₁,h₂,ha]

theorem scale_damping {m b : Path} {L t : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (ht : 0 < t) (ht' : t ≤ 1) {J i : ℕ} (hi : J ≤ i+1) :
    scaleSD m b J ≤ scaleSD m b t⁻¹ * Real.exp (decayPrice L+t*i/16) := by
  have hm := all_scales hp (by linarith)
  have hs := scaleSD_pos hm b t⁻¹
  rcases le_total (J:ℝ) t⁻¹ with h | h
  · apply (scaleSD_mono hp hL h).trans
    apply le_mul_of_one_le_right hs.le
    apply Real.one_le_exp
    have h₀ : 0 ≤ t*i/16 := by positivity
    unfold decayPrice
    linarith only [h₀,hL,sq_nonneg (L+1)]
  · apply (scaleSD_growth hp hL (inv_pos.mpr ht) h).trans
    apply mul_le_mul_of_nonneg_left _ hs.le
    rw [Real.exp_le_exp]
    have h₁ : (J:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hi
    linarith only [scale_price hL ht ((inv_pos.mpr ht).trans_le h),
      mul_le_mul_of_nonneg_left h₁ ht.le,ht']

def rowDecay (L H : ℝ) := 4*Real.exp (decayPrice L-H/2)

theorem damped_row_size {m b : Path} {L t H : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (ht : 0 < t) (ht' : t ≤ 1) {J i : ℕ} (hi : J ≤ i+1) {v : ℝ}
    (hv : √((i:ℝ)+1) * |v| ≤ 4 * Real.exp (-H/2-t*i/16)) :
    |v| * (scaleSD m b J * √(J:ℝ)) ≤ rowDecay L H * scaleSD m b t⁻¹ := by
  have hm := all_scales hp (by linarith)
  have hs := scaleSD_pos hm b J
  have h₁ : √(J:ℝ) * |v| ≤ 4 * Real.exp (-H/2-t*i/16) :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hi))
      (abs_nonneg v)).trans hv
  rw [show |v| * (scaleSD m b J * √(J:ℝ)) = (√(J:ℝ) * |v|) * scaleSD m b J by ring]
  apply (mul_le_mul h₁ (scale_damping hp hL ht ht' hi) hs.le (by positivity)).trans
  rw [rowDecay]
  exact le_of_eq (by
    rw [mul_mul_mul_comm,←Real.exp_add,
      show -H/2-t*i/16+(decayPrice L+t*i/16)=decayPrice L-H/2 by ring]
    ring)

end KacChapterSeven
