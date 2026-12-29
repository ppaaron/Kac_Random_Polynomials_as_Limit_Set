import KacChapterSeven.MarkWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def firstIndex (w : MarkPath) := sInf {j | w ∈ firstHit j}

theorem firstIndex_eq {w : MarkPath} {j : ℕ} (hj : w ∈ firstHit j) : firstIndex w = j := by
  have hf : w ∈ firstHit (firstIndex w) :=
    Nat.sInf_mem (s := {j | w ∈ firstHit j}) ⟨j,hj⟩
  exact by_contra fun hn => disjoint_left.mp (firstHit_disjoint hn) hf hj

theorem position_info {m : Path} {i : ℕ} {w : MarkColumns} (hi : w ∈ positionGood m i) :
    w i ∈ firstHit (firstIndex (w i)) ∧ m i / 10000 ≤ (firstIndex (w i):ℝ)+1 ∧
      (firstIndex (w i):ℝ)+1 ≤ 10000*m i := by
  obtain ⟨j,hj,hj'⟩ := hi.1
  rw [firstIndex_eq hj]
  exact ⟨hj,hj'⟩

theorem position_meas (m : Path) (i : ℕ) : MeasurableSet (positionGood m i) := by
  refine MeasurableSet.inter ((hitWindow_meas _).preimage (measurable_pi_apply i))
    (MeasurableSet.compl (MeasurableSet.iUnion fun l => ?_))
  refine MeasurableSet.inter (MeasurableSet.iUnion fun j => ?_) (MeasurableSet.const _)
  exact ((firstHit_meas j).preimage (measurable_pi_apply _)).inter
    ((hitBy_meas _).preimage (measurable_pi_apply _))

theorem position_local (m : Path) : ColumnLocal (positionGood m) := by
  intro k i hi x y he
  have hh (z u : MarkColumns) (hu : ∀ j ∈ block k, z j = u j) :
      z ∈ clusterCrowded i → u ∈ clusterCrowded i := by
    intro hz
    obtain ⟨l,hl⟩ := mem_iUnion.mp hz
    have hj : i+(l+1) ∈ block k := by rw [← layerIn_cluster hi]; exact hl.2
    obtain ⟨j,hj'⟩ := mem_iUnion.mp hl.1
    refine mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨j,?_⟩,hl.2⟩
    simp only [mem_inter_iff,mem_preimage,hu i hi,hu _ hj] at hj'
    exact hj'
  refine and_congr ?_ (not_congr (Iff.intro (hh x y he) (hh y x fun j hj => (he j hj).symm)))
  simp only [mem_preimage,he i hi]

theorem across_layer_gap {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {i j : ℕ} (hij : i < j) (hc : clusterIndex i ≠ clusterIndex j) :
    100000000*m i < m j := by
  let k := clusterIndex i
  let t := firstLayer k + (k+1)
  have ht : i ≤ t := by
    have h := (cluster_bounds i).2
    rw [firstLayer] at h
    exact Nat.le_of_lt_succ h
  have hj : t+1 ≤ j := by
    by_contra! h
    have hi := (cluster_bounds i).1
    have hv := cluster_index_eq k (j-firstLayer k) (by unfold t at h; unfold k at *; omega)
    rw [Nat.add_sub_of_le (hi.trans hij.le)] at hv
    exact hc hv.symm
  have hm := all_scales hp (by linarith)
  have hmono : Monotone m := monotone_nat_of_le_succ fun i =>
    le_trans (by linarith [hm i]) (mark_spacing hp hL i)
  apply lt_of_lt_of_le _ (hmono hj)
  have he : 100000000 < Real.exp (4*L*((k:ℝ)+1)) := by
    apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr (show (5:ℕ) * (4.1:ℝ) ≤ 4*L*((k:ℝ)+1) by
      push_cast
      linarith only [hL,mul_nonneg (show 0 ≤ L by linarith) (Nat.cast_nonneg k)]))
    rw [Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (100000000:ℝ) < 60^5)
      (pow_le_pow_left₀ (by norm_num) sixty_exp 5)
  rw [show m (t+1) = m t * Real.exp (4*L*((k:ℝ)+1)) from (hp.2 k).2.1,mul_comm (m t)]
  exact (mul_lt_mul_of_pos_right he (by linarith [hm i] : 0 < m i)).trans_le
    (mul_le_mul_of_nonneg_left (hmono ht) (Real.exp_pos _).le)

theorem position_order {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {i j : ℕ} {w : MarkColumns} (hij : i < j)
    (hi : w ∈ positionGood m i) (hj : w ∈ positionGood m j) :
    firstIndex (w i) < firstIndex (w j) := by
  by_cases hc : clusterIndex i = clusterIndex j
  · obtain ⟨l,hl⟩ : ∃ l : ℕ, j = i + (l+1) := ⟨j-i-1,by omega⟩
    by_contra! h
    apply hi.2
    apply mem_iUnion.mpr
    refine ⟨l,?_,?_⟩
    · rw [← hl]
      apply mem_iUnion.mpr
      refine ⟨firstIndex (w i),(position_info hi).1,?_⟩
      apply mem_iUnion₂.mpr
      refine ⟨firstIndex (w j),Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),
        (position_info hj).1⟩
      have ht : 1 ≤ collisionFactor l := by unfold collisionFactor; simp; positivity
      exact (Nat.cast_le.mpr h).trans ((le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) ht))
    · change i+(l+1) ∈ block (clusterIndex i)
      rw [← hl,hc]
      exact Finset.mem_Ico.mpr (cluster_bounds j)
  · have hx := across_layer_gap hp hL hij hc
    have hs : (firstIndex (w i):ℝ) < firstIndex (w j) := by
      linarith only [hx,(position_info hi).2.2,(position_info hj).2.1]
    exact Nat.cast_lt.mp hs

end KacChapterSeven
