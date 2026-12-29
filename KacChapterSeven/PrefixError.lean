import KacChapterSeven.PrefixEvent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

theorem groupEval_poly_sub (m L : ℝ) (x y : Path) (n : ℕ) (s : ℝ) (P : ℝ[X]) :
    groupEval m L (polyPath m P (x-y)) n s =
      groupEval m L (polyPath m P x) n s - groupEval m L (polyPath m P y) n s := by
  simp only [groupEval,polyPath,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

variable {S V : Finset ℝ} {l : ℝ → ℝ} {r n p : ℕ} {P P₀ : ℝ[X]}
  {L Q Y a b s w A D B : ℝ} {x y : Path}

theorem PeakMesh.isolate_peak (g : PeakMesh S l r L Q Y a b)
    (hp : P.natDegree ≤ r) (hn : P ≠ 0) (hs : s ∈ Icc (1/3) Q)
    (hv : V ⊆ S) (hc : V.card = p) (z : ℝ) :
    markPeak S l L (isolatePoly P V z) s ≤ Real.exp (peakLog S l L P s +
      p*Real.log (1+2*Y)) := by
  rw [Real.exp_add,peakLog,Real.exp_log (g.positive hp hn hs)]
  apply markPeak_le g.ne
  intro t ht
  refine (g.term_growth ((Finset.erase_subset z V).trans hv) ht).trans
    (mul_le_mul (peakTerm_le ht) ?_ (Real.exp_pos _).le (g.positive hp hn hs).le)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_erase_le.trans_eq hc))
      (Real.log_nonneg (by linarith [g.width])))

theorem AllTestsSmall.transfer (h : AllTestsSmall w L A s D n x S V l P)
    (ht : GroupControl w L A Q B n r (x-y) S l P₀)
    (g : PeakMesh S l r L Q Y a b) (hp : P.natDegree+p ≤ r) (hn : P ≠ 0)
    (hd : P₀ ∣ P) (hs : s ∈ Icc (1/3) Q) (hv : V ⊆ S) (hc : V.card = p)
    (hA : 0 ≤ A) (hb : B+p*Real.log (1+2*Y) ≤ -D) :
    ∀ z ∈ V, |groupEval w L (polyPath w (isolatePoly P V z) y) n s| ≤
      prefixThreshold S l L A D P s := by
  intro z hz
  have he : (isolatePoly P V z).natDegree ≤ r := natDegree_mul_le.trans
    ((Nat.add_le_add_left ((filterPoly_degree _ _).trans
      (Finset.card_erase_le.trans_eq hc)) _).trans hp)
  have ha := ht _ (dvd_mul_of_dvd_left hd _) he s hs
  rw [groupEval_poly_sub] at ha
  have hj := ha.trans (mul_le_mul_of_nonneg_left
    (g.isolate_peak (by omega) hn hs hv hc z) (by positivity))
  rw [mul_assoc,←Real.exp_add] at hj
  have hm := hj.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show B + (peakLog S l L P s + p*Real.log (1+2*Y)) ≤
      peakLog S l L P s - D by linarith only [hb])) hA)
  rw [abs_sub_comm] at hm
  unfold prefixThreshold
  linarith! only [hm,h z hz,abs_sub_abs_le_abs_sub (groupEval w L (polyPath w (isolatePoly P V z) y) n s)
    (groupEval w L (polyPath w (isolatePoly P V z) x) n s)]

end KacChapterSeven
