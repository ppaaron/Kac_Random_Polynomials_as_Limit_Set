import KacChapterSeven.BandWitness

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

variable {S V : Finset ℝ} {l : ℝ → ℝ} {n p r d : ℕ} {x : Path}
  {m L Q Y a b s h A B : ℝ} {P P₀ : ℝ[X]}

theorem GroupControl.local_value (gc : GroupControl m L A Q B n r x S l P₀)
    (g : PeakMesh S l r L Q Y a b) (hp : P.natDegree+p+d ≤ r)
    (hne : P ≠ 0) (hd : P₀ ∣ P) (hh : 0 < h) (hA : 0 ≤ A)
    (hs : s-5*h ∈ Icc (1/3) Q) (ht : s+5*h ∈ Icc (1/3) Q)
    (hv : V ⊆ S) (hv' : V.card ≤ p)
    (hz : BandWitness m L (polyPath m (P*filterPoly V id) x) n d (s-h) (s+h)) :
    |groupEval m L (polyPath m (P*filterPoly V id) x) n s| ≤
      A * Real.exp (B + secantCenter (peakLog S l L P) s h + p*Real.log (1+2*Y)
        - d*Real.log 2) := by
  obtain ⟨Z,rfl,hz,hz'⟩ := hz
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num),←mul_div_assoc]
  apply many_zeros_small (b:=secantTilt (peakLog S l L P) s h) hh Z hz hz' (by positivity)
  intro t hu
  let F := jetFactor L (secantTilt (peakLog S l L P) s h) s h Z.card t
  have hf : (P*filterPoly V id * F).natDegree ≤ r :=
    natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add_left ((filterPoly_degree _ _).trans hv') _))
      (jetFactor_degree _ _ _ _ _ _)).trans hp)
  have hj := gc _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) hf t
    ⟨by linarith [hs.1,hu.1],by linarith [ht.2,hu.2]⟩
  rw [polyPath_mul m _ F] at hj
  refine hj.trans ((mul_le_mul_of_nonneg_left
    (g.filtered_jet (by omega) hne hh hs ht Z.card hu hv hv') (by positivity)).trans_eq ?_)
  rw [mul_assoc,←Real.exp_add,add_assoc]

def AllTestsSmall (m L A s D : ℝ) (n : ℕ) (x : Path)
    (S V : Finset ℝ) (l : ℝ → ℝ) (P : ℝ[X]) : Prop :=
  ∀ y ∈ V, |groupEval m L (polyPath m (isolatePoly P V y) x) n s| ≤
    A * Real.exp (peakLog S l L P s - D)

theorem GroupControl.small_at (gc : GroupControl m L A Q B n r x S l P₀)
    (g : PeakMesh S l r L Q Y a b) (hp : P.natDegree+p+d ≤ r)
    (hne : P ≠ 0) (hd : P₀ ∣ P) (hh : 0 < h) (hA : 0 ≤ A) (hm : 0 < m)
    (hs : s-5*h ∈ Icc (1/3) Q) (ht : s+5*h ∈ Icc (1/3) Q)
    (hv : V ⊆ S) (hv' : V.card = p)
    (hz : BandWitness m L (polyPath m P x) n (d+p) (s-h) (s+h))
    {D : ℝ} (hc : B + p*Real.log (1+2*Y) + D +
      (secantCenter (peakLog S l L P) s h - peakLog S l L P s) ≤ d*Real.log 2) :
    AllTestsSmall m L A s D n x S V l P := by
  intro y _
  have hy : (V.erase y).card ≤ p := Finset.card_erase_le.trans_eq hv'
  have hw := (hz.remove hm g.pos (V.erase y) id (by omega)).truncate (by omega : d ≤ d+p-(V.erase y).card)
  rw [←polyPath_filter] at hw
  have ha := gc.local_value g hp hne hd hh hA hs ht (Finset.erase_subset _ _ |>.trans hv) hy hw
  exact ha.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hc])) hA)

end KacChapterSeven
