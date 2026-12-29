import KacChapterSeven.MarkEvaluation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem mark_spacing {m b : Path} {L : ℝ} (h : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) : 2*m i ≤ m (i+1) := by
  let k := clusterIndex i
  let j := i-firstLayer k
  obtain ⟨ha,hb⟩ := cluster_bounds i
  rw [firstLayer] at hb
  have he : firstLayer k + j = i := Nat.add_sub_of_le ha
  have hj : j ≤ k+1 := by unfold j k; omega
  have hmi : 0 ≤ m i := zero_le_two.trans (all_scales h (by linarith) _)
  rcases eq_or_lt_of_le hj with e|e
  · have ht := (h.2 k).2.1
    rw [← e,he] at ht
    rw [ht,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hmi
    linarith only [Real.add_one_le_exp (4*L*((k:ℝ)+1)),hL,mul_nonneg (show 0 ≤ L by linarith)
      (Nat.cast_nonneg (α := ℝ) k)]
  · have ht := (h.2 k).1 (j+1) e
    rw [← add_assoc,he,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,← mul_assoc,
      ← (h.2 k).1 j hj,he] at ht
    rw [ht,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 4.1]) hmi

theorem mark_tail_count {m b : Path} {L : ℝ} (h : InwardParameters L m b)
    (hL : 30 ≤ L) (r : ℕ) :
    (marks m) {x | ∃ i ≥ r, (x i).1 ≠ 0} ≤ ENNReal.ofReal (2/m r) := by
  have hm := all_scales h (by linarith)
  have hr : 0 < m r := by linarith [hm r]
  let A (j : ℕ) := {x : MarkPath | (x (r+j)).1 ≠ 0}
  have ha (j : ℕ) : (marks m) (A j) = ENNReal.ofReal (1/m (r+j)) := by
    letI := uniform_prob
    letI := activation_prob (hm (r+j))
    have hp : MeasurePreserving (fun x : MarkPath => (x (r+j)).1) (marks m)
        (activation (m (r+j))) :=
      (measurePreserving_fst (ν := intervalUniform)).comp (marks_eval hm (r+j))
    change (marks m) ((fun x : MarkPath => (x (r+j)).1) ⁻¹' ({0}:Set ℝ)ᶜ) = _
    rw [hp.measure_preimage (measurableSet_singleton _).compl.nullMeasurableSet]
    simp [activation,Measure.add_apply,Measure.smul_apply]
  have hg (j : ℕ) : 2^j*m r ≤ m (r+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,← add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (mark_spacing h hL _)
  let f (j : ℕ) := (1/2:ℝ)^j * (1/m r)
  have hs : Summable f :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _
  have ht : ∑' j, f j = 2/m r := by
    unfold f
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hsub : {x : MarkPath | ∃ i ≥ r, (x i).1 ≠ 0} ⊆ ⋃ j, A j := by
    rintro x ⟨i,hi,hx⟩
    exact mem_iUnion.mpr ⟨i-r,by simpa only [A,mem_setOf_eq,Nat.add_sub_of_le hi] using hx⟩
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le A).trans
  rw [← ht,ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold f; positivity) hs]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [ha]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [div_pow,one_pow,div_mul_div_comm,one_mul]
  exact one_div_le_one_div_of_le (by positivity) (hg j)

end KacChapterSeven
