import KacLimitSet2611.PolynomialNonnegativeComponentCount

set_option autoImplicit false

/-! Compact real bands have at most one component per possible left endpoint.
The endpoint lies at the domain boundary or at one of the two level sets. -/

open Set Filter Metric
open scoped Topology

namespace KacFiniteMomentLimitSet

def closedRealBand (f : ℝ → ℝ) (a l h : ℝ) : Set ℝ :=
  {x | a ≤ x ∧ l ≤ f x ∧ f x ≤ h}

def bandBoundaryLabels (f : ℝ → ℝ) (a l h : ℝ) : Set ℝ :=
  {a} ∪ {x | a ≤ x ∧ (f x = l ∨ f x = h)}

theorem compact_component_isCompact {U : Set ℝ} (hU : IsCompact U) {x : ℝ} (hx : x ∈ U) :
    IsCompact (connectedComponentIn U x) := by
  have hC : IsClosed (connectedComponentIn U x) := by
    rw [connectedComponentIn_eq_image hx]
    exact hU.isClosed.isClosedMap_subtype_val _ isClosed_connectedComponent
  exact hU.of_isClosed_subset hC (connectedComponentIn_subset U x)

theorem compact_component_minimum {U : Set ℝ} (hU : IsCompact U) {x : ℝ} (hx : x ∈ U) :
    IsLeast (connectedComponentIn U x) (sInf (connectedComponentIn U x)) := by
  have hC := compact_component_isCompact hU hx
  have hNE : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨hC.isClosed.csInf_mem hNE hC.bddBelow, fun y hy => csInf_le hC.bddBelow hy⟩

theorem compact_component_maximum {U : Set ℝ} (hU : IsCompact U) {x : ℝ} (hx : x ∈ U) :
    IsGreatest (connectedComponentIn U x) (sSup (connectedComponentIn U x)) := by
  have hC := compact_component_isCompact hU hx
  have hNE : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨hC.isClosed.csSup_mem hNE hC.bddAbove, fun y hy => le_csSup hC.bddAbove hy⟩

theorem compact_component_eq_Icc {U : Set ℝ} (hU : IsCompact U) {x : ℝ} (hx : x ∈ U) :
    connectedComponentIn U x = Icc (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) := by
  have hMin := compact_component_minimum hU hx
  have hMax := compact_component_maximum hU hx
  ext y
  constructor
  · intro hy
    exact ⟨hMin.2 hy, hMax.2 hy⟩
  · intro hy
    exact isPreconnected_connectedComponentIn.convex.ordConnected.out hMin.1 hMax.1 hy

theorem compact_band_component_minimum_label
    {f : ℝ → ℝ} (hf : Continuous f) {a l h : ℝ}
    (hU : IsCompact (closedRealBand f a l h))
    {x : ℝ} (hx : x ∈ closedRealBand f a l h) :
    sInf (connectedComponentIn (closedRealBand f a l h) x) ∈ bandBoundaryLabels f a l h := by
  let U := closedRealBand f a l h
  let m := sInf (connectedComponentIn U x)
  have hMin : IsLeast (connectedComponentIn U x) m := compact_component_minimum hU hx
  have hmU : m ∈ U := connectedComponentIn_subset U x hMin.1
  change a ≤ m ∧ l ≤ f m ∧ f m ≤ h at hmU
  by_cases hma : m = a
  · exact Or.inl hma
  by_cases hml : f m = l
  · exact Or.inr ⟨hmU.1, Or.inl hml⟩
  by_cases hmh : f m = h
  · exact Or.inr ⟨hmU.1, Or.inr hmh⟩
  exfalso
  have hma' : a < m := lt_of_le_of_ne hmU.1 (Ne.symm hma)
  have hml' : l < f m := lt_of_le_of_ne hmU.2.1 (Ne.symm hml)
  have hmh' : f m < h := lt_of_le_of_ne hmU.2.2 hmh
  have hN : ∀ᶠ z in 𝓝 m, z ∈ U := by
    filter_upwards [eventually_gt_nhds hma', hf.continuousAt.eventually (eventually_gt_nhds hml'),
      hf.continuousAt.eventually (eventually_lt_nhds hmh')] with z hz hz₀ hz₁
    exact ⟨hz.le, hz₀.le, hz₁.le⟩
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hN
  have hI : Icc (m - δ / 2) m ⊆ U := by
    intro z hz
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq]
    have hAbs : |z - m| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact hAbs.trans_lt (by linarith)
  have hPre : IsPreconnected (Icc (m - δ / 2) m) :=
    Real.convex_iff_isPreconnected.mp (convex_Icc _ _)
  have hInside : Icc (m - δ / 2) m ⊆ connectedComponentIn U m :=
    hPre.subset_connectedComponentIn ⟨by linarith, le_rfl⟩ hI
  have hEq : connectedComponentIn U x = connectedComponentIn U m := connectedComponentIn_eq hMin.1
  have hLeft : m - δ / 2 ∈ connectedComponentIn U x := by
    rw [hEq]
    exact hInside ⟨le_rfl, by linarith⟩
  have hContra := hMin.2 hLeft
  linarith

theorem compact_band_components_finite_bound
    {f : ℝ → ℝ} (hf : Continuous f) {a l h : ℝ}
    (hU : IsCompact (closedRealBand f a l h))
    (hLabels : (bandBoundaryLabels f a l h).Finite) :
    (KacLimitSet2611.connectedComponentsOfSet (closedRealBand f a l h)).Finite ∧
      (KacLimitSet2611.connectedComponentsOfSet (closedRealBand f a l h)).ncard ≤
        (bandBoundaryLabels f a l h).ncard := by
  let U := closedRealBand f a l h
  let R := bandBoundaryLabels f a l h
  let cc (x : ℝ) := connectedComponentIn U x
  have hCover : KacLimitSet2611.connectedComponentsOfSet U ⊆ cc '' R := by
    rintro J ⟨x, hx, rfl⟩
    let m := sInf (cc x)
    have hm : m ∈ R := compact_band_component_minimum_label hf hU hx
    have hMin : m ∈ cc x := (compact_component_minimum hU hx).1
    exact ⟨m, hm, (connectedComponentIn_eq hMin).symm⟩
  have hFinite := (hLabels.image cc).subset hCover
  exact ⟨hFinite, (Set.ncard_le_ncard hCover (hLabels.image cc)).trans
    (Set.ncard_image_le (f := cc) hLabels)⟩

end KacFiniteMomentLimitSet
