import KacChapterSeven.DeepSigns

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def layerPoint (m : Path) (i : ℕ) := Real.exp (-(1/m i))
def gapRegion (m : Path) := {x : ℝ | |x| ≤ 1 ∧
  ∃ k : ℕ, |x| ∈ Icc (layerPoint m (firstLayer k+(k+1))) (layerPoint m (firstLayer (k+1)))}

theorem gapRegion_meas (m : Path) : MeasurableSet (gapRegion m) := by
  unfold gapRegion
  simp only [setOf_and,setOf_exists]
  exact (measurableSet_le measurable_id.abs measurable_const).inter
    (MeasurableSet.iUnion fun _ => measurableSet_Icc.preimage measurable_id.abs)

theorem gapRegion_subset (m : Path) : gapRegion m ⊆ Icc (-1:ℝ) 1 := fun _ hx => abs_le.mp hx.1

theorem layerPoint_mono {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    Monotone (layerPoint m) := by
  intro i j hij
  exact Real.exp_le_exp.mpr (neg_le_neg (one_div_le_one_div_of_le
    (by linarith [all_scales hp (by linarith) i] : 0 < m i) (sixty_mono hp hL hij)))

theorem sample_in_cluster {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L)
    {d k i : ℕ} {w : MarkColumns} (hd : 10000*L ≤ 60^d)
    (hi : firstLayer k+d ≤ i) (hu : i ≤ firstLayer k+(k+1)) (hg : w ∈ ordinaryGood L m i) :
    markSample L w i ∈ Icc (layerPoint m (firstLayer k)) (layerPoint m (firstLayer k+(k+1))) := by
  have hL' : 30 ≤ L := by linarith
  have hm := all_scales hp (by linarith)
  have ha : 0 < m (firstLayer k) := by linarith [hm (firstLayer k)]
  have hb : 0 < m i := by linarith [hm i]
  have h₀ := (position_info hg.1).2
  have h₁ := (mark_scale_later hp hL' (firstLayer k) d).trans (sixty_mono hp hL' hi)
  constructor
  · unfold layerPoint markSample radMark
    rw [Real.exp_le_exp,neg_le_neg_iff,div_le_div_iff₀ (by positivity) ha]
    linarith only [h₀.1,h₁,mul_le_mul_of_nonneg_left hd ha.le,
      mul_pos (show 0 < L by linarith) ha]
  · apply le_trans _ (layerPoint_mono hp hL' hu)
    unfold layerPoint markSample radMark
    rw [Real.exp_le_exp,neg_le_neg_iff,div_le_div_iff₀ hb (by positivity)]
    linarith only [h₀.2,hb,mul_le_mul_of_nonneg_right hL hb.le]

theorem gap_avoids_samples {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L)
    {d : ℕ} (hd : 10000*L ≤ 60^d) (w : MarkColumns) (v : ℕ) :
    gapRegion m ⊆ unmarkedRegion (ordinaryGood L m) w (markSample L w) (retainedPairs L d v) := by
  intro t ht
  refine ⟨abs_le.mp ht.1,?_⟩
  obtain ⟨l,hl⟩ := ht.2
  intro he
  obtain ⟨i,hi,hact⟩ := mem_iUnion₂.mp he
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hi
  unfold retained pairTrim at hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
  have hm := layerPoint_mono hp (by linarith)
  rcases lt_or_ge l k with h|h
  · have hx := (sample_in_cluster hp hL (k := k) hd (by omega) (by omega) hact.1.1).1
    exact not_lt_of_ge (hl.2.trans ((hm (first_strict.monotone h)).trans hx)) hact.2.1
  · have hx := (sample_in_cluster hp hL (k := k) hd (by omega) (by omega) hact.1.2).2
    have hq := first_strict.monotone h
    exact not_lt_of_ge ((hx.trans (hm (Nat.add_le_add hq (Nat.succ_le_succ h)))).trans hl.1)
      hact.2.2

theorem sample_before_degree {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L)
    {k i v : ℕ} (hi : i ∈ deep k) (hk : k < lastCluster L v)
    (hv : clusterTime L (lastCluster L v) ≤ dyadicLogScale v) :
    10000 * m i ≤ (↑((2:ℕ)^v):ℝ) := by
  have hL' : 30 ≤ L := by linarith
  have ha : 0 < m i := by linarith [all_scales hp (by linarith) i]
  have he : 10000 ≤ Real.exp (4*L*width k) := by
    linarith only [Real.add_one_le_exp (4*L*width k),hL,
      mul_le_mul_of_nonneg_left (width_ge k) (show 0 ≤ L by linarith)]
  rw [mul_comm 10000]
  apply (mul_le_mul_of_nonneg_left he ha.le).trans
  apply ((deep_upper_scale hp hL' hi).trans (sixty_mono hp hL'
    (first_strict.monotone hk))).trans
  rw [cluster_time_eq hp]
  apply (Real.exp_le_exp.mpr hv).trans
  rw [dyadicLogScale_eq,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  push_cast
  exact le_rfl

end KacChapterSeven
