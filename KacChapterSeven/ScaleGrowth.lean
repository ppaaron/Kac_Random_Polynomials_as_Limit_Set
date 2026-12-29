import KacChapterSeven.ScaleDrift

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
include hp hL

theorem scaleSD_jump (i k : ℕ) :
    prefixSD m b (i+k) ≤ prefixSD m b i * Real.exp ((k:ℝ)*(L+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,←mul_assoc]
    exact (scaleSD_step hp hL _).trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)

theorem cut_distance {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    (layerCut m y:ℝ) - layerCut m x ≤ 1+(Real.log y-Real.log x)/2 := by
  have h₀ := Real.log_le_log hx h
  rcases (layerCut_mono hp hL h).eq_or_lt with he | ht
  · rw [he]
    linarith
  let k := layerCut m y-layerCut m x-1
  have hk : layerCut m x+k+1 = layerCut m y := by unfold k; omega
  have h₁ := leadDistance_growth hp hL (layerCut m x) 0 k
  unfold leadDistance at h₁
  have h₂ := Real.log_le_log hx (layerCut_upper hp hL x).le
  have h₃ := Real.log_le_log
    (show 0 < m (layerCut m x+k) by linarith [all_scales hp (by linarith) (layerCut m x+k)])
    ((lt_layerCut hp hL).mp (show layerCut m x+k < layerCut m y from hk.le))
  rw [←hk]
  push_cast
  linarith

theorem scaleSD_growth {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    scaleSD m b y ≤ scaleSD m b x * Real.exp ((1+(Real.log y-Real.log x)/2)*(L+1)) := by
  have hm := all_scales hp (by linarith)
  have ht := layerCut_mono hp hL h
  have hu := scaleSD_jump hp hL (layerCut m x) (layerCut m y-layerCut m x)
  rw [Nat.add_sub_of_le ht,Nat.cast_sub ht] at hu
  apply hu.trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (cut_distance hp hL hx h) (by linarith))) (scaleSD_pos hm b x).le

theorem scaleSD_log_bound {u v : ℝ} (hu : u ≤ v) :
    scaleSD m b (Real.exp v) ≤ scaleSD m b (Real.exp u)*Real.exp ((1+(v-u)/2)*(L+1)) := by
  simpa only [Real.log_exp] using scaleSD_growth hp hL (Real.exp_pos u) (Real.exp_le_exp.mpr hu)

end KacChapterSeven
