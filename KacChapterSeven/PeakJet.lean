import KacChapterSeven.PeakSecant

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def GroupControl (m L A Q B : ℝ) (n r : ℕ) (x : Path) (S : Finset ℝ) (l : ℝ → ℝ)
    (P₀ : ℝ[X]) : Prop :=
  ∀ P : ℝ[X], P₀ ∣ P → P.natDegree ≤ r → ∀ t ∈ Icc (1/3) Q,
    |groupEval m L (polyPath m P x) n t| ≤ A * Real.exp B * markPeak S l L P t

theorem polyPath_mul (m : ℝ) (P R : ℝ[X]) (x : Path) :
    polyPath m (P*R) x = polyPath m R (polyPath m P x) := by
  ext i
  simp only [polyPath,eval_mul]
  ring

theorem polyPath_filter {ι : Type} (m : ℝ) (P : ℝ[X]) (U : Finset ι) (p : ι → ℝ) (x : Path) :
    polyPath m (P*filterPoly U p) x = filterPath m U p (polyPath m P x) := by
  rw [polyPath_mul]
  ext j
  simp only [polyPath,eval_filterPoly,filterPath]

variable {S V : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b s h t : ℝ} {P : ℝ[X]}

theorem PeakMesh.jet (g : PeakMesh S l r L Q Y a b) (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) (hh : 0 < h) (hs : s-5*h ∈ Icc (1/3) Q) (ht : s+5*h ∈ Icc (1/3) Q)
    (k : ℕ) (hu : t ∈ Icc (s-h) (s+h)) :
    markPeak S l L (P * jetFactor L (secantTilt (peakLog S l L P) s h) s h k t) t ≤
      Real.exp (secantCenter (peakLog S l L P) s h) := by
  apply markPeak_le g.ne
  intro x hx
  refine le_trans ?_ (g.secant hp hne hh hs ht hx)
  let d := secantTilt (peakLog S l L P) s h
  have ht' := jetFactor_weight (L:=L) (b:=d) hh hu k x
  rw [sub_eq_add_neg,Real.exp_add] at ht'
  have ha := mul_le_mul_of_nonneg_left ht'
    (show 0 ≤ Real.exp (L*l x)* |P.eval x| by positivity)
  unfold peakTerm polyEnvelope
  rw [eval_mul,abs_mul]
  unfold polyEnvelope d at ha
  convert ha using 1 <;> ring

theorem PeakMesh.filtered_jet (g : PeakMesh S l r L Q Y a b) (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) (hh : 0 < h) (hs : s-5*h ∈ Icc (1/3) Q) (ht : s+5*h ∈ Icc (1/3) Q)
    (k : ℕ) (hu : t ∈ Icc (s-h) (s+h)) (hv : V ⊆ S) {p : ℕ} (hv' : V.card ≤ p) :
    markPeak S l L (P*filterPoly V id * jetFactor L (secantTilt (peakLog S l L P) s h) s h k t) t ≤
      Real.exp (secantCenter (peakLog S l L P) s h + p*Real.log (1+2*Y)) := by
  rw [mul_right_comm P,Real.exp_add]
  apply markPeak_le g.ne
  intro x hx
  refine (g.term_growth hv hx).trans (mul_le_mul ((peakTerm_le hx).trans
    (g.jet hp hne hh hs ht k hu)) ?_ (Real.exp_pos _).le (Real.exp_pos _).le)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv') (Real.log_nonneg (by linarith [g.width]))

end KacChapterSeven
