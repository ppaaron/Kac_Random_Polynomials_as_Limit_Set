import KacChapterSeven.SecantSum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def testBudget (B D Y : ℝ) (p : ℕ) :=
  B + p*Real.log (1+2*Y) + D + p*Real.log 2

variable {G Q h : ℝ} {N : ℕ} {S : Finset ℝ} {l : ℝ → ℝ} {n p r d : ℕ}
  {m L Y a b A B D : ℝ} {P P₀ : ℝ[X]} {x : Path}

theorem SecantGrid.crowded (g : SecantGrid G Q h N) (w : PeakMesh S l r L Q Y a b)
    (hp : P.natDegree ≤ r) (hne : P ≠ 0) {Z : Finset ℝ}
    (hz : ∀ t ∈ Z, t ∈ Icc 1 G)
    (hc : N*testBudget B D Y p + 50*L*Y*h < Z.card*Real.log 2) :
    ∃ i ∈ Finset.range N, testBudget B D Y p +
      (secantCenter (peakLog S l L P) (gridCenter h i) h - peakLog S l L P (gridCenter h i)) <
        (gridZeros Z h i).card*Real.log 2 := by
  by_contra! hf
  have hh := Finset.sum_le_sum hf
  rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  exact hc.not_ge ((mul_le_mul_of_nonneg_right (g.cover_card hz)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
    (hh.trans (add_le_add_right (g.curvature w hp hne) _)))

theorem GroupControl.small_cell (gc : GroupControl m L A Q B n r x S l P₀)
    (g : SecantGrid G Q h N) (w : PeakMesh S l r L Q Y a b) (hp : P.natDegree+p+d ≤ r)
    (hne : P ≠ 0) (hd : P₀ ∣ P) (hA : 0 ≤ A) (hm : 0 < m)
    (hz : BandWitness m L (polyPath m P x) n d 1 G)
    (hb : 0 ≤ B) (hD : 0 ≤ D)
    (hc : N*testBudget B D Y p + 50*L*Y*h < d*Real.log 2) :
    ∃ s ∈ testCenters h N, ∀ V ⊆ S, V.card = p → AllTestsSmall m L A s D n x S V l P := by
  obtain ⟨Z,rfl,hz,he⟩ := hz
  have hp' : P.natDegree ≤ r := by omega
  obtain ⟨i,hi,hc'⟩ := g.crowded w hp' hne hz hc
  let s := gridCenter h i
  have hs : s ∈ testCenters h N := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  obtain ⟨hl,_,hr⟩ := g.mem hs
  let T := gridZeros Z h i
  have ht : T.card ≤ Z.card := Finset.card_filter_le _ _
  have ht' : p ≤ T.card := by
    by_contra! hf
    have ha := mul_le_mul_of_nonneg_left
      (Real.log_nonneg (show 1 ≤ 1+2*Y by linarith [w.width])) (Nat.cast_nonneg (α:=ℝ) p)
    have hj := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf.le)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    unfold testBudget at hc'
    dsimp only [T] at hj
    dsimp only [s] at hl hr
    linarith only [hj,hc',ha,hb,hD,w.midpoint hp' hne g.pos hl hr]
  refine ⟨s,hs,?_⟩
  intro V hv hv'
  apply gc.small_at w (d:=T.card-p) (by omega) hne hd g.pos hA hm hl hr hv hv'
  · exact ⟨T,by omega,fun _ hu => (Finset.mem_filter.mp hu).2,
      fun _ hu => he _ (Finset.mem_filter.mp hu).1⟩
  rw [Nat.cast_sub ht']
  unfold testBudget at hc'
  dsimp only [s,T]
  linarith only [hc']

end KacChapterSeven
