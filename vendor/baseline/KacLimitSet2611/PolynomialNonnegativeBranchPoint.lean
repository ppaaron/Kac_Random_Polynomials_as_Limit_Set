import KacLimitSet2611.PolynomialPositiveComponents

/-! If a separable polynomial has a real root, every nonnegative
component contains a real branch point. -/
open Filter Metric Polynomial Set
open scoped Topology

namespace KacLimitSet2611

theorem exists_root_in_polynomialNonnegativeComponent
    {p : ℝ[X]} (hp : p.Separable) (hR : ∃ a : ℝ, p.IsRoot a)
    {x : ℝ} (hx : x∈polynomialNonnegativeBase p) :
    ∃ a ∈ connectedComponentIn (polynomialNonnegativeBase p) x, p.IsRoot a := by
  let B := polynomialNonnegativeBase p
  let J := connectedComponentIn B x
  have hxJ : x∈J := mem_connectedComponentIn hx
  have hJB : J⊆B := connectedComponentIn_subset B x
  have hJ : IsPreconnected J := isPreconnected_connectedComponentIn
  by_cases hBelow : BddBelow J
  · obtain ⟨a,ha⟩ := exists_isLeast_polynomialNonnegativeComponent hx hBelow
    have hEq : J=connectedComponentIn B a := connectedComponentIn_eq ha.1
    exact ⟨a,ha.1,((polynomialNonnegativeComponent_isLeast_iff hp (hJB ha.1)).mp (hEq ▸ ha)).1⟩
  by_cases hAbove : BddAbove J
  · have hCl : IsClosed J := by
      rw [show J=(Subtype.val : B → ℝ) '' connectedComponent (⟨x,hx⟩:B)
        from connectedComponentIn_eq_image hx]
      exact (isClosed_polynomialNonnegativeBase p).isClosedMap_subtype_val _ isClosed_connectedComponent
    let a := sSup J
    have ha : a∈J := hCl.csSup_mem ⟨x,hxJ⟩ hAbove
    refine ⟨a,ha,?_⟩
    have hEq : J=connectedComponentIn B a := connectedComponentIn_eq ha
    by_contra hnR
    have hne : p.eval a≠0 := hnR
    have hpos : 0<p.eval a := lt_of_le_of_ne (hJB ha) hne.symm
    have hP : ∀ᶠ z in 𝓝 a, 0<p.eval z :=
      p.continuous.continuousAt.eventually (eventually_gt_nhds hpos)
    obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hP
    have hsub : Icc a (a+d/2)⊆B := by
      intro z hz
      have hb : z∈ball a d := by
        rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
        linarith only [hz.2,hd]
      exact (show 0<p.eval z from hBall hb).le
    have hc : IsPreconnected (Icc a (a+d/2)) :=
      Real.convex_iff_isPreconnected.mp (convex_Icc _ _)
    have hIn : Icc a (a+d/2)⊆connectedComponentIn B a :=
      hc.subset_connectedComponentIn ⟨le_rfl,by linarith⟩ hsub
    have hh : a+d/2∈J := hEq ▸ hIn ⟨by linarith,le_rfl⟩
    have hm : a+d/2≤a := le_csSup hAbove hh
    linarith
  · obtain ⟨a,ha⟩ := hR
    obtain ⟨ℓ,hℓ,hℓa⟩ := not_bddBelow_iff.mp hBelow a
    obtain ⟨u,hu,hau⟩ := not_bddAbove_iff.mp hAbove a
    exact ⟨a,hJ.convex.ordConnected.out hℓ hu ⟨hℓa.le,hau.le⟩,ha⟩

end KacLimitSet2611
