import KacChapterSeven.MarkPeak

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

variable {S : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b s : ℝ} {P : ℝ[X]}

def peakCost (r : ℕ) (Y : ℝ) := Real.log (4*(r:ℝ)^6*(1+2*Y))

theorem PeakMesh.positive (h : PeakMesh S l r L Q Y a b) (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) (hs : s ∈ Icc (1/3) Q) :
    0 < markPeak S l L P s := by
  obtain ⟨hw,hl,_⟩ := h.maximum hp hne hs
  exact lt_of_lt_of_le (by positivity) hl

theorem PeakMesh.log_range (h : PeakMesh S l r L Q Y a b) (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) (hs : s ∈ Icc (1/3) Q) :
    peakLog S l L P s - Real.log (weightedMax P L s) ∈ Icc (L*a-1) (L*b) := by
  obtain ⟨hw,hl,hu⟩ := h.maximum hp hne hs
  have ht := h.positive hp hne hs
  have hl' := Real.log_le_log (by positivity) hl
  have hu' := Real.log_le_log ht hu
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_exp,
    Real.log_div hw.ne' (by norm_num)] at hl'
  rw [Real.log_mul (Real.exp_ne_zero _) hw.ne',Real.log_exp] at hu'
  unfold peakLog
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem PeakMesh.cost_one (h : PeakMesh S l r L Q Y a b) (hp : P.natDegree+1 ≤ r)
    (hne : P ≠ 0) (hs : s ∈ Icc (1/3) Q) {t : ℝ} (ht : t ∈ S) :
    Real.log (weightedMax P L s) - peakCost r Y ≤
      Real.log (weightedMax (P*filterPoly {t} id) L s) := by
  have hc := (mul_le_mul_of_nonneg_right (add_le_add_left hs.2 (24:ℝ))
    (Nat.cast_nonneg r)).trans h.cutoff
  have hr := h.large
  have hy := h.width
  have hq := (h.bounds t ht).1
  let F := P*filterPoly {t} id
  have hf : F.natDegree ≤ r := natDegree_mul_le.trans (by
    have := filterPoly_degree {t} id
    simp only [Finset.card_singleton] at this
    omega)
  have hf' : F ≠ 0 := mul_ne_zero hne (filterPoly_ne (by simpa using hq.1))
  obtain ⟨hw,_,hu,_⟩ := weighted_maximum hf hf' h.pos hs.1 h.width hc
  obtain ⟨x,hx,hv⟩ := weighted_window hr (by omega : P.natDegree ≤ r) hne h.pos hs.1 h.width hc
    h.size ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2)
      (by norm_num : (0:ℝ) ≤ 32)).trans h.resolution)
  have hm := (h.maximum (by omega : P.natDegree ≤ r) hne hs).1
  obtain ⟨y,hy',hd⟩ : ∃ y ∈ Icc x (x+1/(r:ℝ)^6), 1/(r:ℝ)^6 ≤ 2* |y-t| := by
    have ha : 0 < 1/(r:ℝ)^6 := by positivity
    by_cases ha' : 1/(r:ℝ)^6 ≤ 2* |x-t|
    · exact ⟨x,⟨le_rfl,by linarith⟩,ha'⟩
    exact ⟨x+1/(r:ℝ)^6,⟨by linarith,le_rfl⟩,by linarith [neg_le_abs (x-t),le_abs_self (x+1/(r:ℝ)^6-t)]⟩
  have he : polyEnvelope F L s y = polyEnvelope P L s y * (|y-t| / (1+t)) := by
    have ht' : 0 < 1+t := by linarith [hq.1]
    simp only [polyEnvelope,F,eval_mul,eval_filterPoly,groupWeight,Finset.prod_singleton,id_eq,
      lossFactor,abs_mul,abs_div,abs_of_pos ht']
    ring
  have hj := hu y (hx.1.trans hy'.1)
  rw [he] at hj
  have hlow : weightedMax P L s / (4*(r:ℝ)^6*(1+2*Y)) ≤ weightedMax F L s := by
    refine le_trans ?_ hj
    have hh : 1/(2*(r:ℝ)^6*(1+2*Y)) ≤ |y-t| / (1+t) := by
      have ht' : 0 < 1+t := by linarith [hq.1]
      rw [div_le_div_iff₀ (by positivity) ht']
      rw [div_le_iff₀ (by positivity)] at hd
      linarith only [hq.2,mul_le_mul_of_nonneg_right hd (show 0 ≤ 1+2*Y by positivity)]
    refine le_trans ?_ (mul_le_mul (hv y hy') hh (by positivity) (by
      exact (show 0 ≤ weightedMax P L s/2 by positivity).trans (hv y hy')))
    exact le_of_eq (by field_simp; ring)
  rw [peakCost,←Real.log_div hm.ne' (by positivity)]
  exact Real.log_le_log (by positivity) hlow

end KacChapterSeven
