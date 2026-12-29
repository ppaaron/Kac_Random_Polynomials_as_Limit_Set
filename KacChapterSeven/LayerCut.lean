import KacChapterSeven.AmplitudeComparison

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def layerCut (m : Path) (x : ℝ) := sInf {i | x < m i}

def scaleSD (m b : Path) (x : ℝ) := prefixSD m b (layerCut m x)

theorem scaleSD_pos {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (x : ℝ) :
    0 < scaleSD m b x := prefixSD_pos hm _ _

variable {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
include hp hL

theorem scale_unbounded (x : ℝ) : ∃ i, x < m i := by
  obtain ⟨i,hi⟩ := exists_nat_gt x
  have h := leadDistance_growth hp hL 0 0 i
  rw [zero_add,leadDistance,leadDistance,hp.1,Real.log_exp] at h
  have hm := all_scales hp (by linarith) i
  use i
  linarith only [hi,h,Real.log_le_sub_one_of_pos (show 0 < m i by linarith),
    Nat.cast_nonneg (α:=ℝ) i]

theorem layerCut_upper (x : ℝ) : x < m (layerCut m x) :=
  Nat.sInf_mem (s:={i | x < m i}) (scale_unbounded hp hL x)

theorem lt_layerCut {x : ℝ} {i : ℕ} : i < layerCut m x ↔ m i ≤ x := by
  constructor
  · exact fun hi => le_of_not_gt (fun h => hi.not_ge (Nat.sInf_le (s:={i | x < m i}) h))
  · exact fun h => lt_of_not_ge fun hi =>
      (layerCut_upper hp hL x).not_ge ((sixty_mono hp hL hi).trans h)

theorem layerCut_mono : Monotone (layerCut m) := by
  intro x y h
  exact Nat.sInf_le (s:={i | x < m i}) (h.trans_lt (layerCut_upper hp hL y))

theorem scaleSD_mono : Monotone (scaleSD m b) :=
  (prefixSD_mono (all_scales hp (by linarith)) b).comp (layerCut_mono hp hL)

theorem layerCut_near {x y : ℝ} (h : y ≤ x*60) :
    layerCut m y ≤ layerCut m x+1 := by
  apply Nat.sInf_le (s:={i | y < m i})
  have h' := mark_scale_later hp hL (layerCut m x) 1
  rw [pow_one] at h'
  exact (h.trans_lt (mul_lt_mul_of_pos_right (layerCut_upper hp hL x) (by norm_num))).trans_le h'

theorem scaleSD_step (i : ℕ) :
    prefixSD m b (i+1) ≤ prefixSD m b i * Real.exp (L+1) := by
  have hm := all_scales hp (by linarith)
  have hi : 0 < m i := by linarith [hm i]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hi)
  apply (amplitude_after hp hL i).2.trans
  apply (mul_le_mul_of_nonneg_right (amplitude_comparison hp hL i).2
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Real.exp_add]
  have h₀ := prefixSD_pos hm b i
  have h₁ := mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    (by positivity : 0 ≤ prefixSD m b i * √(m i) * Real.exp L)
  linarith only [h₁]

theorem scaleSD_near {x y : ℝ} (h : y ≤ x*60) :
    scaleSD m b y ≤ scaleSD m b x * Real.exp (L+1) :=
  (prefixSD_mono (all_scales hp (by linarith)) b (layerCut_near hp hL h)).trans
    (scaleSD_step hp hL _)

end KacChapterSeven
