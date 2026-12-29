import KacChapterSeven.FilterPolynomial

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def peakTerm (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X]) (s x : ℝ) :=
  Real.exp (L*l x) * polyEnvelope P L s x

def markPeak (S : Finset ℝ) (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X]) (s : ℝ) :=
  if h : S.Nonempty then S.sup' h (peakTerm l L P s) else 0

def peakLog (S : Finset ℝ) (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X]) (s : ℝ) :=
  Real.log (markPeak S l L P s)

structure PeakMesh (S : Finset ℝ) (l : ℝ → ℝ) (r : ℕ) (L Q Y a b : ℝ) : Prop where
  large : 0 < r
  pos : 0 < L
  width : 0 < Y
  cutoff : (Q+24)*r ≤ L*Y/12
  size : L ≤ (r:ℝ)^2
  resolution : 32*Real.exp Q ≤ r
  bounds : ∀ x ∈ S, x ∈ Icc 0 (2*Y) ∧ l x ≤ b
  mesh : ∀ x ∈ Icc (0:ℝ) Y, ∃ y ∈ S, y ∈ Icc x (x+1/(r:ℝ)^6) ∧ a ≤ l y

variable {S : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b s : ℝ} {P : ℝ[X]}

theorem peakTerm_le {x : ℝ} (hx : x ∈ S) : peakTerm l L P s x ≤ markPeak S l L P s := by
  rw [markPeak,dif_pos (show S.Nonempty from ⟨x,hx⟩)]
  exact Finset.le_sup' _ hx

theorem markPeak_le (hS : S.Nonempty) {c : ℝ} (h : ∀ x ∈ S, peakTerm l L P s x ≤ c) :
    markPeak S l L P s ≤ c := by
  rw [markPeak,dif_pos hS]
  exact (Finset.sup'_le_iff _ _).mpr h

theorem PeakMesh.ne (h : PeakMesh S l r L Q Y a b) : S.Nonempty := by
  obtain ⟨x,hx,_⟩ := h.mesh 0 ⟨le_rfl,h.width.le⟩
  exact ⟨x,hx⟩

theorem PeakMesh.maximum (h : PeakMesh S l r L Q Y a b) (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) (hs : s ∈ Icc (1/3) Q) :
    0 < weightedMax P L s ∧
    Real.exp (L*a) * (weightedMax P L s/2) ≤ markPeak S l L P s ∧
    markPeak S l L P s ≤ Real.exp (L*b)*weightedMax P L s := by
  have hc := (mul_le_mul_of_nonneg_right (add_le_add_left hs.2 (24:ℝ))
    (Nat.cast_nonneg r)).trans h.cutoff
  obtain ⟨hw,_,hu,_⟩ := weighted_maximum hp hne h.pos hs.1 h.width hc
  obtain ⟨x,hx,hv⟩ := weighted_window h.large hp hne h.pos hs.1 h.width hc h.size
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) (by norm_num : (0:ℝ) ≤ 32)).trans
      h.resolution)
  obtain ⟨y,hy,hyx,hl⟩ := h.mesh x hx
  refine ⟨hw,le_trans ?_ (peakTerm_le hy),markPeak_le h.ne ?_⟩
  · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl h.pos.le)) (hv y hyx)
      (by positivity) (Real.exp_pos _).le
  intro t ht
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.bounds t ht).2 h.pos.le))
    (hu t (h.bounds t ht).1.1) (by unfold polyEnvelope; positivity) (Real.exp_pos _).le

end KacChapterSeven
