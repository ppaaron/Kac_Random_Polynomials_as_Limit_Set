import KacChapterSeven.LayerSum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.gap_after (hl : i ≤ l) :
    layerGap m i l = Real.log (m l)-Real.log (m i) :=
  abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (h.positive i)
    (sixty_mono h.par h.scale.large hl)))

theorem ErrorSetup.gap_before (ha : firstLayer k ≤ l) (hl : l ≤ i) :
    layerGap m i l = 4.1*((i:ℝ)-l) := by
  rw [layerGap,h.near_gap ⟨ha,hl.trans h.scale.index.2⟩,abs_of_nonpos (by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hl])]
  ring

theorem ErrorSetup.below (ha : firstLayer k ≤ l) (hl : l ≤ i) :
    |b l| = |b i| * Real.exp (-L*((i:ℝ)-l)) := by
  rw [h.scale.index.amp_ratio ⟨ha,hl.trans h.scale.index.2⟩ h.par h.scale.large,
    show L*((l:ℝ)-i) = -L*((i:ℝ)-l) by ring]

theorem ErrorSetup.height (ha : firstLayer k ≤ l) :
    |b l| ≤ |b i| * Real.exp (2*L*layerGap m i l) := by
  have hL : 0 < L := by linarith only [h.big]
  rcases le_or_gt l i with he|he
  · rw [h.below ha he]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hg := layerGap_nn m i l
      have hv : 0 ≤ (i:ℝ)-l := sub_nonneg.mpr (Nat.cast_le.mpr he)
      linarith only [mul_nonneg hL.le hg,mul_nonneg hL.le hv])) (abs_nonneg _)
  have hg := h.gap_le l
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr he.le))] at hg
  have hj := scaleSD_jump h.par h.scale.large i (l-i)
  rw [Nat.add_sub_of_le he.le,Nat.cast_sub he.le] at hj
  have hh : √(m l) ≤ √(m i)*Real.exp (layerGap m i l) := by
    have hw := h.positive i
    have ht := h.positive l
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hw.le,sq,←Real.exp_add,
      ←Real.log_le_log_iff ht (by positivity),Real.log_mul hw.ne' (Real.exp_ne_zero _),
      Real.log_exp,h.gap_after he.le]
    rw [h.gap_after he.le] at hg
    linarith only [hg,Nat.cast_le (α:=ℝ) |>.mpr he.le]
  have hb := mul_le_mul hj hh (Real.sqrt_nonneg _) (by
    have := prefixSD_pos h.scales b i
    positivity)
  refine (amplitude_comparison h.par h.scale.large l).2.trans
    ((mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (amplitude_comparison h.par h.scale.large i).1 (Real.exp_pos _).le)
  rw [mul_mul_mul_comm, mul_assoc (prefixSD _ _ _ * _),←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (prefixSD_pos h.scales _ _).le (Real.sqrt_nonneg _))
  rw [Real.exp_le_exp]
  have ht : (i:ℝ)+1 ≤ l := by exact_mod_cast he
  have hd : 2 ≤ layerGap m i l := by linarith only [hg,ht]
  linarith only [mul_le_mul_of_nonneg_left hg hL.le,mul_le_mul_of_nonneg_left hd hL.le,
    mul_le_mul_of_nonneg_right h.big (layerGap_nn m i l),hg,hd]

end KacChapterSeven
