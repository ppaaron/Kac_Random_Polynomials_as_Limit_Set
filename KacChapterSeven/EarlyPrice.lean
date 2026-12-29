import KacChapterSeven.LayerRolle

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def earlyPart (m b : Path) (N : ℕ) (w : MarkTable) (j : ℕ) :=
  ∑ i ∈ Finset.Ico (localCut m j) N, markTerm b (w j) i

def earlyPrice (m : Path) (L : ℝ) (N : ℕ) (w : MarkTable) (j : ℕ) :=
  (L+1)*∑ i ∈ Finset.range N, leadWeight m 0 (i,j)*flagAt (i,j) w

theorem lead_single_nonneg {w : MarkTable} (hv : validMarks (byLayer w))
    (m : Path) (i j : ℕ) : 0 ≤ leadWeight m 0 (i,j)*flagAt (i,j) w := by
  have h : flagAt (i,j) w = 0 ∨ flagAt (i,j) w = 1 := (hv i j).1
  apply mul_nonneg _ (h.elim (fun h => h.ge) (fun h => zero_le_one.trans h.ge))
  unfold leadWeight
  split_ifs with h
  · exact add_nonneg zero_le_one h
  · exact le_rfl

theorem earlyPrice_nonneg {w : MarkTable} (hv : validMarks (byLayer w))
    (m : Path) {L : ℝ} (hL : 30 ≤ L) (N j : ℕ) : 0 ≤ earlyPrice m L N w j :=
  mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => lead_single_nonneg hv m _ _)

theorem earlyPrice_total {m : Path} {L A : ℝ} {n : ℕ} {w : MarkTable}
    (hL : 30 ≤ L) (ha : w ∉ advanceFailure m n A) (N : ℕ) :
    ∑ j ∈ Finset.range (n+1), earlyPrice m L N w j ≤ (L+1)*(advanceBound A*Real.log n) := by
  have hu : leadSum m 0 N n w ≤ advanceBound A*Real.log n :=
    (not_le.mp (fun h => ha ⟨N,h⟩)).le
  rw [leadSum,markRectangle,Finset.sum_product,Finset.sum_comm] at hu
  unfold earlyPrice
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hu (by linarith)

theorem early_growth {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {i j : ℕ} (hi : localCut m j ≤ i) :
    |b i| ≤ scaleSD m b ((j:ℝ)+1)*√((j:ℝ)+1) *
      Real.exp ((L+1)*(1+leadDistance m i j)) := by
  let x := (j:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hm := all_scales hp (by linarith)
  have hj : x ≤ m i := (layerCut_upper hp hL x).le.trans (sixty_mono hp hL hi)
  have hd : 0 ≤ leadDistance m i j := sub_nonneg.mpr (Real.log_le_log hx hj)
  have hr : √(m i) = √x * Real.exp (leadDistance m i j/2) := by
    have he : Real.exp (leadDistance m i j/2)^2 = m i/x := by
      rw [←Real.exp_nat_mul,show ↑(2:ℕ)*(leadDistance m i j/2) = leadDistance m i j by
        push_cast; ring,leadDistance,Real.exp_sub,Real.exp_log (hx.trans_le hj),Real.exp_log hx]
    rw [←Real.sqrt_sq (show 0 ≤ √x * Real.exp (leadDistance m i j/2) by positivity),
      mul_pow,Real.sq_sqrt hx.le,he,mul_div_cancel₀ _ hx.ne']
  apply (prefix_amplitude hm b ((lt_layerCut hp hL).mpr (le_refl (m i)))).trans
  rw [hr]
  apply (mul_le_mul_of_nonneg_right (scaleSD_growth hp hL hx hj) (by positivity)).trans
  rw [mul_mul_mul_comm,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (scaleSD_pos hm _ _).le (Real.sqrt_nonneg _))
  rw [Real.exp_le_exp]
  change (1+leadDistance m i j/2)*(L+1)+leadDistance m i j/2 ≤ _
  nlinarith

end KacChapterSeven
