import KacChapterSeven.PackingPrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def narrowBad (m : Path) (M i r : ℕ) (X : ℝ) :=
  thinFailure m M i r ∪
    sparseFailure (m i) X (ratePower r (-50)) (testLayers i r (thinDepth r)) r ∪
    jointFailure (m i) X (4*(1+X)) (ratePower r 10040) (ratePower r 10040)
      (testLayers i r (thinDepth r)) ∪
    (bottomFailure m M i r ∪ jointFailure (m i) X (4*(1+X)) (ratePower r 5000000)
      (ratePower r 5000000) (nearLayers i r))

def wideBad (m : Path) (i r : ℕ) (Y : ℝ) :=
  meshFailure (m i) Y (ratePower r (-80000)) (i-gridDepth r) ∪
    jointFailure (m i) (2*Y) (ratePower r (-10000000))
      (ratePower r 10100) (ratePower r 5000000) (nearLayers i r)

variable {m b : Path} {M n i k r : ℕ} {L X Y : ℝ}

theorem GroupScale.narrow_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : WindowSize M r) (hx : 0 ≤ X) (hu : X ≤ ratePower r 4) (hv : X ≤ (r:ℝ)^2)
    (R : Measure GapArray) :
    BadWindow m R (i-nearbyDepth r) (i+nearbyDepth r+1)
      (Prod.snd ⁻¹' narrowBad m M i r X) (highRate r) := by
  letI := table_probability (all_scales hp (by linarith [g.large]))
  have hj := testLayers_range (i:=i) h.thin
  refine BadWindow.flags (Real.exp_pos _).le
    ((((thin_flag h.toRateScale).union (sparse_flag hj)).union (joint_flag hj)).union
      ((bottom_flag m M i r).union (joint_flag (testLayers_range (le_refl (nearbyDepth r)))))) ?_
  unfold narrowBad
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (KacChapterSeven.thin_price g hp h)
        (g.sparse_price hp h.toRateScale hx hu))) (g.thin_price hp h.toRateScale hx hu)))
    ((measureReal_union_le _ _).trans (add_le_add
      ((bottom_tail hp g h.reference h.M_le).trans h.two)
      (g.bottom_price hp h.toRateScale hx hv)))).trans ?_)
  linarith only [h.budget,show 0 < flagPrice r from Real.exp_pos _]

theorem GroupScale.wide_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hx : 0 ≤ Y) (hu : 2*Y ≤ (r:ℝ)^2) :
    FlagWindow (i-nearbyDepth r) (i+nearbyDepth r+1) (wideBad m i r Y) ∧
    (tableLaw m).real (wideBad m i r Y) ≤ (highRate r)^2 := by
  letI := table_probability (all_scales hp (by linarith [g.large]))
  have hj := testLayers_range (i:=i) (le_refl (nearbyDepth r))
  refine ⟨(mesh_flag (hj (g.back h.grid).2)).union (joint_flag hj),?_⟩
  unfold wideBad
  refine (measureReal_union_le _ _).trans ((add_le_add
    (g.mesh_price hp h hx (by linarith)) (g.packing_price hp h (by positivity) hu)).trans ?_)
  linarith only [h.budget,show 0 < flagPrice r from Real.exp_pos _]

end KacChapterSeven
