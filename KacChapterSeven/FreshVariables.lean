import KacChapterSeven.JetRescale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def freshProb (m : Path) (T x : ℝ) := 1/m (freshLayer m T x)
def freshWidth (m b : Path) (T x : ℝ) := |b (freshLayer m T x)| / 4 / scaleSD m b x
def freshCut (m : Path) (T x : ℝ) (j : ℕ) :=
  max (freshLayer m T x+1) (localCut m j)
def freshSample (m b : Path) (T x : ℝ) (j : ℕ) (w : MarkTable) :=
  truncatedCoeff b (freshCut m T x j) (w j) / scaleSD m b x

theorem freshSample_meas (m b : Path) (T x : ℝ) (j : ℕ) :
    Measurable (freshSample m b T x j) :=
  ((truncatedCoeff_meas _ _).comp (measurable_pi_apply j)).div_const _

theorem freshSample_independent {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (T x : ℝ) :
    iIndepFun (freshSample m b T x) (tableLaw m) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  exact iIndepFun_infinitePi (P:=fun _ => markSpaceLaw m)
    (X:=fun j w => truncatedCoeff b (freshCut m T x j) w / scaleSD m b x)
    (fun _ => (truncatedCoeff_meas _ _).div_const _)

theorem freshSample_noise {m b : Path} (hm : ∀ i, 2 ≤ m i) (T x : ℝ)
    (hb : 0 < |b (freshLayer m T x)|) (j : ℕ) (z : ℝ) :
    ((tableLaw m).map (freshSample m b T x j)).real
      (Icc (z-freshWidth m b T x) (z+freshWidth m b T x)) ≤ 1-freshProb m T x := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  have hj : freshLayer m T x < freshCut m T x j := Nat.lt_of_succ_le (le_max_left _ _)
  have h := (noise_truncated hm hj hb).div (scaleSD_pos hm b x)
  have ht := h.transfer ((truncatedCoeff_meas _ _).div_const _)
    (measurePreserving_eval_infinitePi (fun _ : ℕ => markSpaceLaw m) j)
  have hp : freshProb m T x ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (show 1 ≤ m (freshLayer m T x) by linarith [hm (freshLayer m T x)]) |>.trans (by norm_num)
  exact ht.real (freshSample_meas _ _ _ _ _) hp z

theorem freshSample_local {m b : Path} {L T x : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (ht : 3 ≤ T) (hx : T^12 ≤ x) {j : ℕ} (hj : x/T^6 ≤ (j:ℝ)+1) (w : MarkTable) :
    freshSample m b T x j w = localCoeff m b j (w j)/scaleSD m b x := by
  have he : freshLayer m T x+1 ≤ localCut m j :=
    (lt_layerCut hp hL).mpr ((fresh_scale hp hL ht hx).trans hj)
  rw [freshSample,freshCut,max_eq_right he,localCoeff]

end KacChapterSeven
