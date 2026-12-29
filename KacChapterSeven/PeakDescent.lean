import KacChapterSeven.PeakPacking

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def peakExcess (S : Finset ℝ) (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X]) (s : ℝ) :=
  peakLog S l L P s - Real.log (weightedMax P L s)

def peakPenalty (r : ℕ) (Y : ℝ) := peakCost r Y + Real.log (1+2*Y)

variable {S U : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b s H : ℝ} {P : ℝ[X]}

theorem PeakMesh.penalty (h : PeakMesh S l r L Q Y a b) : 0 ≤ peakPenalty r Y := by
  have hy := h.width
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.large
  exact add_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr)) (by linarith)))
    (Real.log_nonneg (by linarith))

theorem PeakMesh.descent (h : PeakMesh S l r L Q Y a b) (hp : P.natDegree+U.card ≤ r)
    (hne : P ≠ 0) (hs : s ∈ Icc (1/3) Q) (hu : U ⊆ S)
    (hrem : ∀ x ∈ S, x ∉ U → peakTerm l L P s x ≤ Real.exp (peakLog S l L P s - H)) :
    peakExcess S l L (P*filterPoly U id) s ≤
      peakExcess S l L P s + U.card*peakPenalty r Y - H := by
  obtain ⟨hf,hfn⟩ := h.degree hp hne hu
  have ht : peakLog S l L (P*filterPoly U id) s ≤
      peakLog S l L P s - H + U.card*Real.log (1+2*Y) := by
    apply (Real.log_le_iff_le_exp (h.positive hf hfn hs)).mpr
    rw [Real.exp_add]
    apply markPeak_le h.ne
    intro x hx
    by_cases hx' : x ∈ U
    · simp only [peakTerm,polyEnvelope,eval_mul,filterPoly_zero hx',mul_zero,abs_zero,zero_mul]
      positivity
    exact (h.term_growth hu hx).trans
      (mul_le_mul_of_nonneg_right (hrem x hx hx') (Real.exp_pos _).le)
  unfold peakExcess peakPenalty
  linarith only [ht,h.cost hp hne hs hu]

theorem PeakMesh.total_descent {C : Finset ℝ} (h : PeakMesh S l r L Q Y a b)
    (hp : P.natDegree+U.card ≤ r) (hne : P ≠ 0) (hc : ∀ t ∈ C, t ∈ Icc (1/3) Q)
    (hs : s ∈ C) (hu : U = peakSet S l L P s H) :
    (∑ t ∈ C, peakExcess S l L (P*filterPoly U id) t) ≤
      (∑ t ∈ C, peakExcess S l L P t) + C.card*(U.card*peakPenalty r Y) - H := by
  classical
  have hu' : U ⊆ S := hu ▸ Finset.filter_subset _ _
  have hd (t : ℝ) (ht : t ∈ C) : peakExcess S l L (P*filterPoly U id) t ≤
      peakExcess S l L P t + U.card*peakPenalty r Y - if t = s then H else 0 := by
    apply h.descent hp hne (hc _ ht) hu'
    intro x hx hh
    split_ifs with he
    · subst t
      rw [hu] at hh
      exact le_of_not_ge (fun hg => hh (Finset.mem_filter.mpr ⟨hx,hg⟩))
    rw [sub_zero,peakLog,Real.exp_log (h.positive (by omega) hne (hc _ ht))]
    exact peakTerm_le hx
  refine (Finset.sum_le_sum hd).trans_eq ?_
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,hs]

end KacChapterSeven
