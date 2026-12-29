import KacFiniteMomentLimitSet.CompactBandComponents

set_option autoImplicit false

open Set Filter Metric KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

def intervalOutsideOpenBands {ι : Type*} (a b : ℝ) (S : Finset ι) (lo hi : ι → ℝ) : Set ℝ :=
  Icc a b ∩ ⋂ i ∈ S, (Ioo (lo i) (hi i))ᶜ

theorem intervalOutsideOpenBands_isCompact {ι : Type*} (a b : ℝ) (S : Finset ι) (lo hi : ι → ℝ) :
    IsCompact (intervalOutsideOpenBands a b S lo hi) := by
  have hClosed : IsClosed (intervalOutsideOpenBands a b S lo hi) :=
    isClosed_Icc.inter (isClosed_iInter (fun _ => isClosed_iInter (fun _ => isOpen_Ioo.isClosed_compl)))
  exact isCompact_Icc.of_isClosed_subset hClosed (fun _ hx => hx.1)

theorem open_band_complement_component_minimum_label
    {ι : Type*} {a b : ℝ} (S : Finset ι) (lo hi : ι → ℝ) {x : ℝ}
    (hx : x ∈ intervalOutsideOpenBands a b S lo hi) :
    sInf (connectedComponentIn (intervalOutsideOpenBands a b S lo hi) x) ∈
      ({a} ∪ hi '' (S : Set ι)) := by
  classical
  let U := intervalOutsideOpenBands a b S lo hi
  let m := sInf (connectedComponentIn U x)
  have hCompact : IsCompact U := intervalOutsideOpenBands_isCompact a b S lo hi
  have hMin : IsLeast (connectedComponentIn U x) m := compact_component_minimum hCompact hx
  have hmU : m ∈ U := connectedComponentIn_subset U x hMin.1
  by_contra hLabel
  have hma : m ≠ a := fun h => hLabel (Or.inl h)
  have hmhi (i : ι) (hiS : i ∈ S) : m ≠ hi i := by
    intro h
    exact hLabel (Or.inr ⟨i, hiS, h.symm⟩)
  have ham : a < m := lt_of_le_of_ne hmU.1.1 (Ne.symm hma)
  have hBand (i : ι) (hiS : i ∈ S) :
      ∀ᶠ y in 𝓝 m, y ≤ m → y ∉ Ioo (lo i) (hi i) := by
    by_cases hLeft : m ≤ lo i
    · exact Eventually.of_forall (fun y hy hIn => (not_lt_of_ge (hy.trans hLeft)) hIn.1)
    · have hLow : lo i < m := lt_of_not_ge hLeft
      have hNot : m ∉ Ioo (lo i) (hi i) :=
        mem_iInter.mp (mem_iInter.mp hmU.2 i) hiS
      have hUpper : hi i ≤ m := le_of_not_gt (fun h => hNot ⟨hLow, h⟩)
      have hUpper' : hi i < m := lt_of_le_of_ne hUpper (Ne.symm (hmhi i hiS))
      filter_upwards [eventually_gt_nhds hUpper'] with y hy _hym hIn
      exact (not_lt_of_ge hy.le) hIn.2
  have hBands : ∀ᶠ y in 𝓝 m, ∀ i ∈ S, y ≤ m → y ∉ Ioo (lo i) (hi i) :=
    (Filter.eventually_all_finite S.finite_toSet).mpr hBand
  have hN : ∀ᶠ y in 𝓝 m, a < y ∧ ∀ i ∈ S, y ≤ m → y ∉ Ioo (lo i) (hi i) := by
    filter_upwards [eventually_gt_nhds ham, hBands] with y hy hBandY
    exact ⟨hy, hBandY⟩
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hN
  have hLeftInterval : Icc (m - δ / 2) m ⊆ U := by
    intro y hy
    have hDist : |y - m| < δ := by
      have hh : |y - m| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2, hδ]⟩
      exact hh.trans_lt (by linarith only [hδ])
    have hData := hBall (show y ∈ Metric.ball m δ by rw [Metric.mem_ball, Real.dist_eq]; exact hDist)
    refine ⟨⟨hData.1.le, hy.2.trans hmU.1.2⟩, ?_⟩
    exact mem_iInter.mpr (fun i => mem_iInter.mpr (fun hiS => hData.2 i hiS hy.2))
  have hPre : IsPreconnected (Icc (m - δ / 2) m) :=
    Real.convex_iff_isPreconnected.mp (convex_Icc _ _)
  have hInside : Icc (m - δ / 2) m ⊆ connectedComponentIn U m :=
    hPre.subset_connectedComponentIn ⟨by linarith only [hδ], le_rfl⟩ hLeftInterval
  have hEq : connectedComponentIn U x = connectedComponentIn U m := connectedComponentIn_eq hMin.1
  have hLeft : m - δ / 2 ∈ connectedComponentIn U x := by
    rw [hEq]
    exact hInside ⟨le_rfl, by linarith only [hδ]⟩
  have hh := hMin.2 hLeft
  linarith only [hh, hδ]

theorem intervalOutsideOpenBands_component_bound
    {ι : Type*} (a b : ℝ) (S : Finset ι) (lo hi : ι → ℝ) :
    (connectedComponentsOfSet (intervalOutsideOpenBands a b S lo hi)).Finite ∧
      (connectedComponentsOfSet (intervalOutsideOpenBands a b S lo hi)).ncard ≤ S.card + 1 := by
  let U := intervalOutsideOpenBands a b S lo hi
  let R : Set ℝ := {a} ∪ hi '' (S : Set ι)
  let cc (x : ℝ) := connectedComponentIn U x
  have hR : R.Finite := (finite_singleton a).union (S.finite_toSet.image hi)
  have hCover : connectedComponentsOfSet U ⊆ cc '' R := by
    rintro J ⟨x, hx, rfl⟩
    let m := sInf (cc x)
    have hm : m ∈ R := open_band_complement_component_minimum_label S lo hi hx
    have hMin : m ∈ cc x := (compact_component_minimum (intervalOutsideOpenBands_isCompact a b S lo hi) hx).1
    exact ⟨m, hm, (connectedComponentIn_eq hMin).symm⟩
  have hFinite := (hR.image cc).subset hCover
  have hCardR : R.ncard ≤ S.card + 1 := by
    calc
      _ ≤ ({a} : Set ℝ).ncard + (hi '' (S : Set ι)).ncard := Set.ncard_union_le _ _
      _ ≤ 1 + S.card := by
        simp only [ncard_singleton]
        exact Nat.add_le_add_left ((Set.ncard_image_le (f := hi) S.finite_toSet).trans_eq (by simp)) 1
      _ = _ := Nat.add_comm _ _
  exact ⟨hFinite, (Set.ncard_le_ncard hCover (hR.image cc)).trans
    ((Set.ncard_image_le (f := cc) hR).trans hCardR)⟩

end KacSecondMomentLimitSet
