import KacChapterSeven.GapZones

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def windowSum (m b : Path) (L : ℝ) (n : ℕ) (z : GapWorld) (s : Bool) :=
  ∑ k ∈ Finset.range (gapHorizon L n), ∑ j ∈ keptWindows m b L (gapTrim n) n z (k,s),
    ((gapWindowRoots m b L n (gapSplice L (gapTrim n) n z) (k,s) j).ncard:ℝ)

theorem windowSum_bound {m b : Path} {L η : ℝ} {n : ℕ} {z : GapWorld}
    (hz : GoodWindows m b L η n z) :
    windowSum m b L n z true + windowSum m b L n z false ≤ gapTotal L n (rotatedCount L) z := by
  have hh := hz.2
  rw [gapLabels,Finset.sum_product] at hh
  simp only [Fintype.sum_bool,Finset.sum_add_distrib] at hh
  exact hh

theorem side_gap_upper {m b : Path} {L ρ : ℝ} (hm : ∀ k, 2 ≤ m k)
    (hL : 30 ≤ L) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : GapWorld) (s : Bool),
    let x := byDegree b (gapSplice L (gapTrim n) n z)
    x ∉ sliceExcess (badAnnuli m b L n z) n (gapSign s) ρ →
    sideRoots x n (gapSign s) (gapZone L n) ≤ windowSum m b L n z s + ρ*Real.log n := by
  filter_upwards [gapZone_cover hL hr m b] with n hn z s
  intro x he
  let P := kacPolynomial (fun j => gapSign s ^ j * x j) n
  let S := fun k => keptWindows m b L (gapTrim n) n z (k,s)
  let U := fun k => ⋃ j ∈ S k, windowZone (cellStart L k j)
  have h₁ := (realRootCount_mono P (hn z s)).trans ((realRootCount_union_le _ _ _).trans
    (Nat.add_le_add (realRootCount_union_finset_le_sum P (Finset.range (gapHorizon L n)) U)
      (realRootCount_union_finset_le_sum P _ annulusZone)))
  have hv := (Nat.cast_le (α:=ℝ)).mpr h₁
  push_cast at hv
  refine hv.trans (add_le_add ?_ (le_of_not_ge he))
  apply Finset.sum_le_sum
  intro k _
  have hu := (Nat.cast_le (α:=ℝ)).mpr
    (realRootCount_union_finset_le_sum P (S k) (fun j => windowZone (cellStart L k j)))
  rw [Nat.cast_sum] at hu
  exact hu.trans (Finset.sum_le_sum fun j _ => side_window hm b L n _ (k,s) j)

def gapCount (L : ℝ) (n : ℕ) (x : Path) :=
  sideRoots x n 1 (gapZone L n) + sideRoots x n (-1) (gapZone L n)

theorem gap_zone_upper {m b : Path} {L ρ δ : ℝ} (hm : ∀ k, 2 ≤ m k)
    (hL : 30 ≤ L) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ z, GoodWindows m b L (δ/64) n z →
      let x := byDegree b (gapSplice L (gapTrim n) n z)
      x ∉ shortAnnuli n (fun _ => 1) δ ρ →
      x ∉ shortAnnuli n (fun _ => -1) δ ρ →
      gapCount L n x ≤ gapTotal L n (rotatedCount L) z + 2*ρ*Real.log n := by
  filter_upwards [side_gap_upper (b:=b) hm hL hr,badAnnuli_budget (δ:=δ) hL hr m b]
    with n he hc z hz
  intro x h₁ h₂
  have hp := he z true (fun hh => h₁ (hc z hz 1 hh))
  have hq := he z false (fun hh => h₂ (hc z hz (-1) hh))
  change sideRoots x n (gapSign true) _ + sideRoots x n (gapSign false) _ ≤ _
  linarith only [hp,hq,windowSum_bound hz]

end KacChapterSeven
