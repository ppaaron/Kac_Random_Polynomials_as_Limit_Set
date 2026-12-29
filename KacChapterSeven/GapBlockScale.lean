import KacChapterSeven.LaplaceIntervals

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def gapBlockLength (B T : ℝ) (w : ℕ) := ⌈(B*(T^w)^4)^2⌉₊

theorem gap_block_bounds {B T : ℝ} (hb : 1 ≤ B) (ht : 1 ≤ T) (w : ℕ) :
    0 < gapBlockLength B T w ∧ B ≤ √(gapBlockLength B T w) ∧
      B * (gapBlockLength B T w:ℝ)^(-(1:ℝ)/2) ≤ Real.exp (-(w*Real.log T))^4 ∧
      √(gapBlockLength B T w) ≤ 2*B*(T^w)^4 := by
  have ha := hb.trans (le_mul_of_one_le_right (zero_le_one.trans hb) (one_le_pow₀
    (one_le_pow₀ ht (n:=w)) (n:=4)))
  have hv : B*(T^w)^4 ≤ √(gapBlockLength B T w) := Real.le_sqrt_of_sq_le (Nat.le_ceil _)
  have hd : 0 < gapBlockLength B T w := Nat.ceil_pos.mpr (by positivity)
  refine ⟨hd,(le_mul_of_one_le_right (zero_le_one.trans hb)
    (one_le_pow₀ (one_le_pow₀ ht))).trans hv,?_,?_⟩
  · rw [neg_div,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,Real.exp_neg,Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le ht),inv_pow,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hv
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have ht' : (gapBlockLength B T w:ℝ) < (B*(T^w)^4)^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ht',one_le_pow₀ ha (n:=2)]

def gapPower (P : ℕ) := 4*probe P+2

theorem gap_block_slack {B : ℝ} {n : ℕ} (hb : 1 ≤ B) (ht : 1024 ≤ logHorizon n) (P : ℕ) :
    blockSlack (gapBlockLength B (logHorizon n) (probe P)) n ≤
      B*logHorizon n ^ gapPower P := by
  have hu : 1 ≤ logHorizon n := by linarith
  have hh := (gap_block_bounds hb hu (probe P)).2.2.2
  unfold blockSlack gapPower
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 512*logHorizon n)).trans
  rw [pow_add,pow_mul']
  linarith only [mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ B*logHorizon n*(logHorizon n ^ probe P)^4)]

end KacChapterSeven
