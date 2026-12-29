import KacChapterSeven.JetFactor

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def secantCenter (v : ℝ → ℝ) (s h : ℝ) := (v (s-5*h)+v (s+5*h))/2

def secantTilt (v : ℝ → ℝ) (s h : ℝ) := (v (s-5*h)-v (s+5*h))/(10*h)

theorem secant_endpoint (v : ℝ → ℝ) {s h : ℝ} (hh : 0 < h) (c : ℝ) :
    ∃ u, (u = s-5*h ∨ u = s+5*h) ∧
      v u + secantTilt v s h * (u-s) = secantCenter v s h ∧
      (secantTilt v s h - c)*(u-s) = 5*h* |secantTilt v s h - c| := by
  by_cases hc : secantTilt v s h - c ≤ 0
  · refine ⟨_,Or.inl rfl,?_,by rw [abs_of_nonpos hc]; ring⟩
    unfold secantCenter secantTilt
    field_simp
    ring
  refine ⟨_,Or.inr rfl,?_,by rw [abs_of_nonneg (le_of_not_ge hc)]; ring⟩
  unfold secantCenter secantTilt
  field_simp
  ring

variable {S : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b s h t : ℝ} {P : ℝ[X]}

theorem PeakMesh.secant (g : PeakMesh S l r L Q Y a b) (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) (hh : 0 < h) (hs : s-5*h ∈ Icc (1/3) Q) (ht : s+5*h ∈ Icc (1/3) Q)
    {x : ℝ} (hx : x ∈ S) :
    peakTerm l L P s x * Real.exp (5*h* |secantTilt (peakLog S l L P) s h-L*x|) ≤
      Real.exp (secantCenter (peakLog S l L P) s h) := by
  let v := peakLog S l L P
  obtain ⟨u,hu,he,he'⟩ := secant_endpoint v (s:=s) hh (L*x)
  have hi : u ∈ Icc (1/3) Q := hu.elim (fun e => e ▸ hs) (fun e => e ▸ ht)
  rw [peakTerm_shift l L P s u x,mul_assoc,←Real.exp_add,←he,Real.exp_add (v u)]
  have ha : peakTerm l L P u x ≤ Real.exp (v u) := by
    rw [show v u = Real.log (markPeak S l L P u) by rfl,Real.exp_log (g.positive hp hne hi)]
    exact peakTerm_le hx
  exact mul_le_mul ha (Real.exp_le_exp.mpr (by
    change L*x*(u-s)+5*h* |secantTilt v s h-L*x| ≤ secantTilt v s h * (u-s)
    linarith only [he'])) (Real.exp_pos _).le
    (Real.exp_pos _).le

theorem PeakMesh.midpoint (g : PeakMesh S l r L Q Y a b) (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) (hh : 0 < h) (hs : s-5*h ∈ Icc (1/3) Q) (ht : s+5*h ∈ Icc (1/3) Q) :
    peakLog S l L P s ≤ secantCenter (peakLog S l L P) s h := by
  have hi : s ∈ Icc (1/3) Q := ⟨by linarith [hs.1],by linarith [ht.2]⟩
  apply (Real.log_le_iff_le_exp (g.positive hp hne hi)).mpr
  apply markPeak_le g.ne
  intro x hx
  refine le_trans ?_ (g.secant hp hne hh hs ht hx)
  exact le_mul_of_one_le_right (by unfold peakTerm polyEnvelope; positivity)
    (Real.one_le_exp_iff.mpr (by positivity))

end KacChapterSeven
