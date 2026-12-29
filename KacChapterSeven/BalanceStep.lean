import KacChapterSeven.LocalRecursion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem drift_step {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {k i : ℕ} (hl : firstLayer k ≤ i) (hu : i < firstLayer k+(k+1)) :
    |b i| / m i ≤ |truncatedMean m b (i+1)| ∧
    |truncatedMean m b (i+1)| ≤ 2 * (|b i| / m i) := by
  have h := ordinary_drift hp hL k (j:=i-firstLayer k) (by omega)
  rw [Nat.add_sub_of_le hl] at h
  have hi : 0 < m i := by linarith [all_scales hp (by linarith) i]
  have h' : |truncatedMean m b (i+1)-truncatedMean m b i| = 3/2*(|b i| / m i) := by
    rw [truncatedMean_succ,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),
      abs_div,abs_of_pos hi]
  have h₁ := abs_sub_le (truncatedMean m b (i+1)) 0 (truncatedMean m b i)
  rw [sub_zero,zero_sub,abs_neg,h'] at h₁
  have h₂ := abs_sub_le (truncatedMean m b (i+1)) (truncatedMean m b i) 0
  rw [sub_zero,sub_zero,h'] at h₂
  constructor <;> linarith only [h,h₁,h₂]

theorem within_factor {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {k i : ℕ} (hl : firstLayer k ≤ i) (hu : i < firstLayer k+(k+1)) :
    |b i| * 40 ≤ |b (i+1)| ∧ |b (i+1)| ≤ |b i| * Real.exp L := by
  have hm := all_scales hp (by linarith)
  have h₀ := large_ratio hL
  rcases (show i+1 ≤ firstLayer k+(k+1) from hu).eq_or_lt with he | h
  · have he' : firstLayer (k+1) = i+1+1 := by rw [firstLayer,he]
    have hzero := truncatedMean_zero hp hm (k+1)
    rw [he',truncatedMean_succ] at hzero
    have hi : 0 < m i := by linarith [hm i]
    have hj : 0 < m (i+1) := by linarith [hm (i+1)]
    have hd : |truncatedMean m b (i+1)| = 3/2*(|b (i+1)|/(m i*Real.exp 4.1)) := by
      rw [eq_neg_of_add_eq_zero_left hzero,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),
        abs_div,abs_of_pos hj,consecutive_scale hp hl hu]
    obtain ⟨h₁,h₂⟩ := drift_step hp hL hl hu
    rw [hd] at h₁ h₂
    field_simp at h₁ h₂
    constructor
    · linarith only [h₁,mul_le_mul_of_nonneg_left sixty_exp (abs_nonneg (b i))]
    · linarith only [h₂,mul_le_mul_of_nonneg_left (show 4*Real.exp 4.1 ≤ 3*Real.exp L by
        linarith [q_le]) (abs_nonneg (b i))]
  · rw [consecutive_amplitude hp hl h]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _), le_rfl⟩

end KacChapterSeven
