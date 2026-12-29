import KacChapterSeven.LayerInterference

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacFiniteMomentLimitSet

def ordinaryGood (L : ℝ) (m : Path) (i : ℕ) := positionGood m i \ blockInterference L m i

theorem ordinaryGood_meas (L : ℝ) (m : Path) (i : ℕ) : MeasurableSet (ordinaryGood L m i) :=
  (position_meas _ _).diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    interference_meas _ _ _ _)

theorem ordinaryGood_local (L : ℝ) (m : Path) : ColumnLocal (ordinaryGood L m) := by
  intro k i hi x y he
  have hh (z u : MarkColumns) (hu : ∀ j ∈ block k, z j = u j) :
      z ∈ blockInterference L m i → u ∈ blockInterference L m i := by
    intro hz
    obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hl' : l ∈ block k := by rw [← layerIn_cluster hi]; exact hl
    refine mem_iUnion₂.mpr ⟨l,hl,mem_iUnion.mpr ⟨j,?_⟩⟩
    simp only [mem_inter_iff,mem_preimage,hu i hi,hu l hl'] at hj
    exact hj
  exact and_congr (position_local m k i hi x y he)
    (not_congr (Iff.intro (hh x y he) (hh y x fun j hj => (he j hj).symm)))

theorem ordinaryGood_probability {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) : (columns m).real (ordinaryGood L m i)ᶜ ≤ 0.03528 := by
  have h := blockInterference_prob (by linarith : 0 < L) (all_scales hp (by linarith)) i
  rw [ordinaryGood,diff_eq,compl_inter,compl_compl]
  exact (measureReal_union_le _ _).trans ((add_le_add (positionGood_prob hp hL i) h).trans
    (by norm_num))

theorem reliable_good {L : ℝ} {m b : Path} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (d : ℕ) : ReliableColumns m (ordinaryGood L m) d := by
  have h (i) : (columns m).real (ordinaryGood L m i)ᶜ ≤ 0.037 :=
    (ordinaryGood_probability hp hL i).trans (by norm_num)
  exact ⟨ordinaryGood_meas _ _,ordinaryGood_local _ _,fun _ i _ => ⟨h i,h _⟩⟩

theorem witness_lower {L : ℝ} {m b : Path} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (d : ℕ) : ∀ᵐ w ∂columns m, ∀ᶠ v : ℕ in atTop,
      1.34*rho L*dyadicLogScale v ≤ witnesses L (ordinaryGood L m) d v w :=
  ordinary_layer_lower hp hL (reliable_good hp hL d)

theorem markSample_order {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (w : MarkColumns) :
    StrictMonoOn (markSample L w) {i | w ∈ ordinaryGood L m i} := by
  intro i hi j hj hij
  exact radMark_strict (by linarith : 0 < L) (position_order hp hL hij hi.1 hj.1)

theorem good_discounted {L : ℝ} {m : Path} {w : MarkColumns} {k i l : ℕ}
    (hi : i ∈ block k) (hl : l ∈ block k) (hg : w ∈ ordinaryGood L m i) (N : ℕ) :
    discounted (markSample L w i) N (afterMark (tailStart i l (firstIndex (w i))) (w l)) ≤
      massBudget i l / (m l * (1-markSample L w i)) := by
  by_contra! hh
  apply hg.2
  have hj : l ∈ block (clusterIndex i) := by rw [layerIn_cluster hi]; exact hl
  exact mem_iUnion₂.mpr ⟨l,hj,mem_iUnion.mpr ⟨firstIndex (w i),(position_info hg.1).1,
    mem_iUnion.mpr ⟨N,hh⟩⟩⟩

end KacChapterSeven
