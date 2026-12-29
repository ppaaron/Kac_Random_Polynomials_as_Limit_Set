import KacChapterSeven.GroupCutoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def occupied (S : Finset MarkIndex) (w : MarkTable) :=
  S.filter fun i => flagAt i w = 1

def flagMass (m : Path) (S : Finset MarkIndex) := ∑ i ∈ S, 1/m i.1

theorem occupied_eq {S : Finset MarkIndex} {w v : MarkTable}
    (h : flagPattern S w = flagPattern S v) : occupied S w = occupied S v := by
  apply Finset.filter_congr
  intro i hi
  have he : decide (flagAt i w = 1) = decide (flagAt i v = 1) := congrFun h ⟨i,hi⟩
  simpa using he

theorem occupied_sum {w : MarkTable} (hw : validMarks (byLayer w)) (S : Finset MarkIndex) :
    ((occupied S w).card:ℝ) = ∑ i ∈ S, flagAt i w := by
  rw [occupied,←Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  have hh : flagAt i w = 0 ∨ flagAt i w = 1 := (hw i.1 i.2).1
  rcases hh with h|h <;> simp [h]

theorem flagMass_nn {m : Path} (hm : ∀ i, 2 ≤ m i) (S : Finset MarkIndex) :
    0 ≤ flagMass m S :=
  Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one (by linarith [hm i.1]))

theorem occupied_tail {m : Path} (hm : ∀ i, 2 ≤ m i) (S : Finset MarkIndex) {t : ℝ}
    (ht : 0 ≤ t) (c u : ℝ) :
    (tableLaw m).real {w | u ≤ c*((occupied S w).card:ℝ)} ≤
      Real.exp (-t*u+flagMass m S*(Real.exp (t*c)-1)) := by
  letI := table_probability hm
  have he : {w | u ≤ c*((occupied S w).card:ℝ)} =ᵐ[tableLaw m]
      {w | u ≤ ∑ i ∈ S, c*flagAt i w} := by
    filter_upwards [(byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)] with w hw
    change (u ≤ c*((occupied S w).card:ℝ)) = (u ≤ ∑ i ∈ S,c*flagAt i w)
    rw [occupied_sum hw,Finset.mul_sum]
  rw [measureReal_congr he,flagMass,Finset.sum_mul]
  exact weighted_marks hm S (fun _ => c) ht u

theorem occupied_upper {m : Path} (hm : ∀ i, 2 ≤ m i) (S : Finset MarkIndex)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    (tableLaw m).real {w | u ≤ ((occupied S w).card:ℝ)} ≤
      Real.exp (-t*u+flagMass m S*(Real.exp t-1)) := by
  simpa only [one_mul,mul_one] using occupied_tail hm S ht 1 u

theorem occupied_lower {m : Path} (hm : ∀ i, 2 ≤ m i) (S : Finset MarkIndex)
    {u : ℝ} (hu : 4*u ≤ flagMass m S) :
    (tableLaw m).real {w | ((occupied S w).card:ℝ) ≤ u} ≤ Real.exp (-(flagMass m S)/4) := by
  have h := occupied_tail hm S (show (0:ℝ) ≤ 1 by norm_num) (-1) (-u)
  simp only [neg_one_mul,neg_le_neg_iff,one_mul] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hv := half_geometric 1
  norm_num at hv
  linarith [mul_le_mul_of_nonneg_left hv (flagMass_nn hm S)]

end KacChapterSeven
