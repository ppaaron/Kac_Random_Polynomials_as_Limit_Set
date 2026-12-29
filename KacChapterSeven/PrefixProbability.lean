import KacChapterSeven.IsolatedSamples

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def prefixThreshold (S : Finset ℝ) (l : ℝ → ℝ) (L A D : ℝ) (P : ℝ[X]) (s : ℝ) :=
  2*(A*Real.exp (peakLog S l L P s - D))

theorem PrefixPicks.probability {m b : Path} {L w A Y s H D : ℝ} {n T p : ℕ} {i : ℝ → ℕ × ℕ}
    {l : ℝ → ℝ} {S V : Finset ℝ} {E : Set GapWorld} {P : ℝ[X]}
    (h : PrefixPicks m b L n T w A l V i E) (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hh : 0 < gapTrim n) (hA : 0 < A) (hy : 0 ≤ Y) (hb : ∀ t ∈ S, t ∈ Icc 0 (2*Y))
    (hv : PeakWitness S V l L P s H (Real.exp (-H)) p) (hl : Real.log (1+2*Y) ≤ H)
    (hd : (2*p+1)*H + 4 ≤ D/2) {σ : ℝ} (hσ : |σ| = 1)
    (R : Measure GapArray) [IsProbabilityMeasure R]
    (he : MeasurableSet E) (hf : ∀ y ∈ V, FreshStable (i y) E) :
    (R.prod (tableLaw m)).real
      (E ∩ prefixEvent b L n T σ w s (prefixThreshold S l L A D P s) V P) ≤
        Real.exp (-(p*D/2))*(R.prod (tableLaw m)).real E := by
  let δ := Real.exp (-D/2-2)
  have hδ : 0 < δ := Real.exp_pos _
  let F (y : ℝ) := {z | |prefixValue b L n T σ w s (isolatePoly P V y) z| ≤
    prefixThreshold S l L A D P s}
  have ht (y) (hym : y ∈ V) : prefixThreshold S l L A D P s ≤ δ *
      (A * peakTerm l L (isolatePoly P V y) s y) := by
    unfold prefixThreshold δ
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hv.diagonal hy hb hym hl) hA.le) hδ.le)
    rw [mul_left_comm (Real.exp _),←Real.exp_add,mul_left_comm (2:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [hd]
  have hu (y) (hym : y ∈ V) (z) (hz : z ∈ E) (u v : ℝ)
      (hu : freshPair (i y) z u ∈ F y) (hv' : freshPair (i y) z v ∈ F y) :
      |u-v| ≤ 2*δ := by
    have hc := (Real.exp_pos _).trans_le (hv.diagonal hy hb hym hl)
    exact thin_test_diameter (mul_pos hA hc)
      (h.increment hp hL hh hym hz u v hσ s (isolatePoly P V y)).ge hu hv' (ht y hym)
  have hs (y) (hym : y ∈ V) (t) (_ : t ∈ V) (hyt : y ≠ t) (z) (hz : z ∈ E) (u : ℝ) :
      freshPair (i y) z u ∈ F t ↔ z ∈ F t := by
    simp only [F,mem_setOf_eq,h.off_diagonal hp hL hh hym hyt hz]
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  have hr := fresh_finite hm R V i F he (fun _ _ =>
    measurableSet_le (prefixValue_meas _ _ _ _ _ _ _ _).abs measurable_const)
    hf hs (by positivity) hu
  refine hr.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  rw [hv.2.1,show -(p*D/2) = (p:ℝ)*(-D/2) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  unfold δ
  rw [Real.exp_sub (-D/2)]
  have h2 : 4 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  field_simp
  linarith

end KacChapterSeven
