import KacChapterSeven.BlockFragments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def blockSlack (d n : ℕ) := 512*logHorizon n*√d

theorem block_distance {d i j : ℕ} (hd : 0 < d) :
    (j/d-i/d)*d ≤ j-i+d := by
  rw [Nat.sub_mul]
  have := Nat.div_mul_le_self j d
  have := Nat.lt_div_mul_add (a:=i) hd
  omega

theorem coarse_deviation {d n i j : ℕ} {A : ℝ} (hd : 0 < d) (hn : 1 ≤ logHorizon n)
    (ha : 0 ≤ A) (hs : blockSlope A n ≤ 1) :
    growingBlockDeviation (fun _ => d) A (1/16) 1 n (i/d) (j/d) ≤
      300*logHorizon n*√d + blockSlope A n*√(j-i:ℕ) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hl := horizon_pos n
  have hb : (↑(j/d-i/d:ℕ):ℝ)*d ≤ (↑(j-i:ℕ):ℝ)+d := by exact_mod_cast block_distance hd
  have h : √((↑(j/d-i/d:ℕ):ℝ)*d) ≤ √(j-i:ℕ)+√d := by
    apply (Real.sqrt_le_sqrt hb).trans
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (j-i)),Real.sq_sqrt hd'.le,
      mul_nonneg (Real.sqrt_nonneg (↑(j-i:ℕ):ℝ)) (Real.sqrt_nonneg (d:ℝ))]
  unfold growingBlockDeviation
  simp only [Real.rpow_one,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
  have h₁ : 8*logHorizon n/(1/16/√d) = 128*logHorizon n*√d := by field_simp; ring
  have h₂ (r : ℝ) : 2*√(A*r*(8*logHorizon n)) = blockSlope A n*√r := by
    rw [show A*r*(8*logHorizon n) = logHorizon n*(8*A)*r by ring]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hl.le]
    unfold blockSlope
    ring
  unfold logHorizon at h₁ h₂
  rw [mul_add,h₁,h₂,←show logHorizon n = Real.log ((n:ℝ)+2) from rfl]
  have hs' : 0 ≤ blockSlope A n := by unfold blockSlope; positivity
  linarith only [mul_le_mul_of_nonneg_left h hs',mul_le_mul_of_nonneg_right
    (hs.trans hn) (Real.sqrt_nonneg (d:ℝ)),mul_nonneg hl.le (Real.sqrt_nonneg (d:ℝ))]

end KacChapterSeven
