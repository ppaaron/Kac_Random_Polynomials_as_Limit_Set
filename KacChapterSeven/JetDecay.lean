import KacChapterSeven.GapRegularity

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def jetExponent (P : ℕ) := 2*gapPower P+2

theorem segment_decay {n k P : ℕ} {L H u : ℝ}
    (hL : 30 ≤ L) (hH : 0 ≤ H) (hn : 2 ≤ n)
    (ht : 2 ≤ Real.log n) (he : 1+9*third (gaussianReal 0 1) ≤ Real.log n)
    (hk : width k ≤ Real.log n) (hu : gapInterior L H n k u) :
    segmentCost L H P n k * Real.exp (-u) ≤
      66 * (Real.log n)^jetExponent P * Real.exp (-(H/4)) := by
  let T := Real.log n
  have h₂ : 2 ≤ T := ht
  have h1 : 1 ≤ T := by linarith
  have ht' := Real.log_natCast_nonneg n
  have ha := gapStart_pos hL k
  have hw : leftWeight L H k * Real.exp (-u) ≤ Real.exp (-(H/4)) := by
    rw [leftWeight,←Real.exp_add,Real.exp_le_exp]
    linarith only [hu.1]
  have h₀ : 1 ≤ leftWeight L H k := Real.one_le_exp_iff.mpr (by positivity)
  have hgt : Real.exp (gapStart L k/2) ≤ leftWeight L H k :=
    Real.exp_le_exp.mpr (by linarith)
  have hg : gapBudget L k ≤ 9*T^2*leftWeight L H k := by
    have hf := mul_le_mul (pow_le_pow_left₀ (width_pos k).le hk 2) hgt
      (Real.exp_pos _).le (sq_nonneg _)
    have hl : T ≤ T^2*leftWeight L H k :=
      (le_self_pow₀ h1 (by decide : 2 ≠ 0)).trans (le_mul_of_one_le_right (sq_nonneg _) h₀)
    change width k ^ 2 * _ ≤ T^2 * _ at hf
    change _ ≤ T at he
    unfold gapBudget gapHeight
    linarith only [hf,he,hl]
  have hh : logHorizon n ^ gapPower P ≤ T ^ (2*gapPower P) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (horizon_pos n).le
    exact (horizon_compare hn).2.trans (show 2*T ≤ T^2 by nlinarith)
  have ho : gapOffset L P n k ≤ 18*T^jetExponent P*leftWeight L H k := by
    unfold gapOffset jetExponent
    rw [pow_add]
    have h := mul_le_mul hg hh (pow_nonneg (horizon_pos n).le _)
      (by exact mul_nonneg (by positivity) (zero_le_one.trans h₀))
    linarith only [h]
  have hc : rowExponent 6 n + 1 ≤ 12*T^jetExponent P := by
    unfold rowExponent
    change (6+5)*T+1 ≤ _
    linarith only [h1,le_self_pow₀ h1 (show jetExponent P ≠ 0 by unfold jetExponent; omega)]
  have hs : segmentCost L H P n k ≤ 66*T^jetExponent P * leftWeight L H k := by
    unfold segmentCost earlyCap
    linarith only [mul_le_mul_of_nonneg_right hc (zero_le_one.trans h₀),ho]
  refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_
  rw [mul_assoc (66*_)]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

end KacChapterSeven
