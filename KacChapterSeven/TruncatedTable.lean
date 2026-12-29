import KacChapterSeven.GapOutliers

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def tableLimit (A : ℝ) (n : ℕ) :=
  ⌊advanceBound A*Real.log n + Real.log ((n:ℝ)+1)⌋₊ + 1

theorem flag_below_limit {L A : ℝ} {m b : Path} {n i j : ℕ} {w : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hv : validMarks (byLayer w))
    (ha : w ∉ advanceFailure m n A) (hj : j ≤ n) (hf : flagAt (i,j) w = 1) :
    i < tableLimit A n := by
  have h := leadDistance_growth hp hL 0 j i
  have hu := advance_max hv ha hj hf
  rw [zero_add] at h
  unfold leadDistance at h hu
  rw [hp.1,Real.log_exp] at h
  have h' := Real.log_le_log (by positivity)
    (show (j:ℝ)+1 ≤ n+1 by gcongr)
  have ht : (i:ℝ) < tableLimit A n := lt_of_le_of_lt
    (by linarith only [h,hu,h',Nat.cast_nonneg (α:=ℝ) i])
    (Nat.lt_succ_floor (advanceBound A*Real.log n + Real.log ((n:ℝ)+1)))
  exact_mod_cast ht

theorem flag_truncation {L A : ℝ} {m b : Path} {n : ℕ} {w : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hv : validMarks (byLayer w))
    (ha : w ∉ advanceFailure m n A) {j : ℕ} (hj : j ≤ n) :
    ∑' i, markTerm b (w j) i = ∑ i ∈ Finset.range (tableLimit A n), markTerm b (w j) i := by
  apply tsum_eq_sum
  intro i hi
  have h : flagAt (i,j) w = 0 ∨ flagAt (i,j) w = 1 := (hv i j).1
  have hz := h.resolve_right (fun he => hi
    (Finset.mem_range.mpr (flag_below_limit hp hL hv ha hj he)))
  change ((w j).2 i).1 = 0 at hz
  rw [markTerm,hz,mul_zero,zero_mul]

def totalOutliers (L H A : ℝ) (m : Path) (n : ℕ) (w : MarkTable) (k : ℕ) :=
  gapOutliers L H m n w (markRectangle (tableLimit A n) n) k

theorem mem_totalOutliers {L H A : ℝ} {m b : Path} {n k : ℕ} {w : MarkTable} {p : ℕ × ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hH : 0 ≤ H)
    (hv : validMarks (byLayer w)) (ha : w ∉ advanceFailure m n A) :
    p ∈ totalOutliers L H A m n w k ↔ p.2 ≤ n ∧ flagAt p w = 1 ∧
      affectsGap L H n m p k := by
  rw [totalOutliers,mem_gapOutliers hH]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
    (flag_below_limit hp hL hv ha h.1 h.2.1),Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)⟩

theorem gap_outlier_tail {L : ℝ} {m b : Path} {n : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (A : ℝ) (hn : 3 ≤ n) :
    (tableLaw m).real {w | ∃ H : ℝ, 0 ≤ H ∧ ∃ g : Finset ℕ, (∀ k ∈ g, liveGap L H n k) ∧
      advanceBound A * Real.log n ≤
        (∑ k ∈ g, ((totalOutliers L H A m n w k).card:ℝ)) * (H/2)} ≤ (n:ℝ)^(-A) := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  haveI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  haveI : IsProbabilityMeasure (tableLaw m) := by unfold tableLaw; infer_instance
  apply le_trans _ (advance_bound hp hL A hn)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [(byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)]
    with w hw
  rintro ⟨H,hH,g,hg,hu⟩
  by_contra ha
  exact (gapOutliers_bound hL hH hw ha (markRectangle (tableLimit A n) n) g hg).not_ge hu

end KacChapterSeven
