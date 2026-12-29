import KacChapterSeven.GapNorm

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def fineError (Q : ℕ) (T : ℝ) := (T^Q)⁻¹

def gapMesh (Q : ℕ) (T : ℝ) := gaussianCellJetGridSize (T^2) 1 (fineError Q T)

theorem grid_parameters (B : ℕ) {T : ℝ} (h : 64 ≤ T) :
    let Q := 128*B+4
    0 < fineError Q T ∧ fineError Q T ≤ 1 ∧
    T^2 / ((gapMesh Q T:ℝ)+1) ≤ fineError Q T ∧
    2 * (4*fineError Q T) ≤ Real.exp (-(128*(B*Real.log T))) ∧
    ((gapMesh Q T:ℝ)+2)*(8*(2*fineError Q T)^2) ≤ Real.exp (-(128*(B*Real.log T))) := by
  let Q := 128*B+4
  let δ := fineError Q T
  have ht : 0 < T := by linarith
  have hd : 0 < δ := by unfold δ fineError; positivity
  have hd1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1:ℝ) ≤ T))
  have hu : ((gapMesh Q T:ℝ)+2)*δ ≤ T^2+3 := by
    simpa only [mul_one] using (le_div_iff₀ hd).mp
      (gaussianCellJetGrid_size (sq_nonneg T) (le_refl 1) hd hd1)
  have hp : 64 * (T^2+3) * δ ≤ Real.exp (-(128*(B*Real.log T))) := by
    rw [←mul_assoc, show 128*(B:ℝ) = ((128*B:ℕ):ℝ) by push_cast; rfl,Real.exp_neg,
      Real.exp_nat_mul,Real.exp_log ht]
    unfold δ fineError Q
    rw [pow_add, mul_inv_rev,←mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    nlinarith [show (4096:ℝ) ≤ T^2 by nlinarith,sq_nonneg (T^2-4096)]
  refine ⟨hd,hd1,?_,?_,?_⟩
  · simpa only [mul_one] using gaussianCellJetGrid_mesh (T^2) 1 hd
  · have hh := mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ 64 * (T^2+3) by nlinarith) hd.le
    change 2 * (4*δ) ≤ _
    nlinarith only [hh,hp]
  · have hh := mul_le_mul_of_nonneg_right hu (show 0 ≤ 32 * δ by positivity)
    have ha := mul_nonneg (show 0 ≤ T^2+3 by positivity) hd.le
    change ((gapMesh Q T:ℝ)+2)*(8*(2*δ)^2) ≤ _
    nlinarith only [hh,hp,ha]

end KacChapterSeven
