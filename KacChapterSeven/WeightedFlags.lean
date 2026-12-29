import KacChapterSeven.LatticePremium

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m : Path} {S : Finset MarkIndex} {w : MarkTable}

theorem occupied_weight (hw : validMarks (byLayer w)) (S : Finset MarkIndex)
    (c : MarkIndex → ℝ) :
    (∑ i ∈ occupied S w, c i) = ∑ i ∈ S, c i*flagAt i w := by
  rw [occupied,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hh : flagAt i w = 0 ∨ flagAt i w = 1 := (hw i.1 i.2).1
  rcases hh with h|h <;> simp [h]

theorem occupied_weight_tail (hm : ∀ i, 2 ≤ m i) (S : Finset MarkIndex)
    (c : MarkIndex → ℝ) (H : ℝ) :
    (tableLaw m).real {w | H ≤ ∑ i ∈ occupied S w, c i} ≤
      Real.exp (-1/2*H+∑ i ∈ S, flagCost (1/2) (fun j => m j.1) c i) := by
  have he : {w | H ≤ ∑ i ∈ occupied S w, c i} =ᵐ[tableLaw m]
      {w | H ≤ ∑ i ∈ S, c i*flagAt i w} := by
    filter_upwards [(byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)] with w hw
    change (H ≤ ∑ i ∈ occupied S w, c i) = (H ≤ ∑ i ∈ S, c i*flagAt i w)
    rw [occupied_weight hw]
  rw [measureReal_congr he,neg_div]
  exact weighted_marks hm S c (by norm_num : (0:ℝ) ≤ 1/2) H

theorem flagAt_one (hm : ∀ i, 2 ≤ m i) (i : MarkIndex) :
    (tableLaw m).real {w | flagAt i w = 1} = 1/m i.1 := by
  have ht : 0 < m i.1 := by linarith [hm i.1]
  have he := (flag_law hm i).measureReal_preimage (measurableSet_singleton (1:ℝ)).nullMeasurableSet
  refine he.trans ?_
  simp [measureReal_def,activation,Measure.add_apply,Measure.smul_apply,ht.le]

theorem occupied_at_tail (hm : ∀ i, 2 ≤ m i) (S : Finset MarkIndex) {i : MarkIndex}
    (hi : i ∈ S) {c : MarkIndex → ℝ} (hc : c i = 0) (H : ℝ) :
    (tableLaw m).real ({w | flagAt i w = 1} ∩ {w | H ≤ ∑ j ∈ occupied S w, c j}) ≤
      1/m i.1 * Real.exp (-1/2*H+∑ j ∈ S, flagCost (1/2) (fun p => m p.1) c j) := by
  classical
  have h₁ : UsesFlags {i} {w | flagAt i w = 1} := by
    intro w v he
    have hh : decide (flagAt i w = 1) = decide (flagAt i v = 1) :=
      congrFun he ⟨i,Finset.mem_singleton_self _⟩
    simpa using hh
  have h₂ : UsesFlags (S.erase i) {w | H ≤ ∑ j ∈ occupied S w, c j} := by
    have h (w : MarkTable) : (∑ j ∈ occupied S w, c j) =
        ∑ j ∈ occupied (S.erase i) w, c j := by
      simp only [occupied,Finset.sum_filter]
      rw [←Finset.add_sum_erase _ _ hi]
      simp [hc]
    intro w v he
    simp only [mem_setOf_eq,h w,h v,occupied_eq he]
  rw [h₁.independent hm h₂ (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
    flagAt_one hm]
  exact mul_le_mul_of_nonneg_left (occupied_weight_tail hm _ _ _) (by
    have ht : 0 < m i.1 := by linarith [hm i.1]
    positivity)

end KacChapterSeven
