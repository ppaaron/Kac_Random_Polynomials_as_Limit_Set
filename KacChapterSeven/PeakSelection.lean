import KacChapterSeven.PeakDescent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

variable {S C : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b H δ : ℝ} {P : ℝ[X]}

theorem PeakMesh.select (h : PeakMesh S l r L Q Y a b)
    (hc : ∀ t ∈ C, t ∈ Icc (1/3) Q) (hne : P ≠ 0) {J c : ℕ}
    (hd : P.natDegree+J*c ≤ r) (hcost : C.card*(c*peakPenalty r Y) ≤ H/2)
    (hsteps : C.card*(L*b-(L*a-1)) < J*(H/2)) :
    ∃ U ⊆ S, U.card ≤ J*c ∧ ∀ t ∈ C, c < (peakSet S l L (P*filterPoly U id) t H).card := by
  classical
  by_contra! hf
  let f (U : Finset ℝ) := P*filterPoly U id
  have hi (j : ℕ) (hj : j ≤ J) : ∃ U ⊆ S, U.card ≤ j*c ∧
      (∑ t ∈ C, peakExcess S l L (f U) t) ≤ C.card*(L*b) - j*(H/2) := by
    induction j with
    | zero =>
      refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      simp only [f,filterPoly,Finset.prod_empty,mul_one,Nat.cast_zero,zero_mul,sub_zero]
      exact (Finset.sum_le_sum (s:=C) (f:=peakExcess S l L P) (g:=fun _ => L*b)
        (fun t ht => (h.log_range (by omega) hne (hc _ ht)).2)).trans_eq (by simp)
    | succ j ih =>
      obtain ⟨U,hu,hu',he⟩ := ih (by omega)
      have hJ := Nat.mul_le_mul_right c hj
      rw [Nat.succ_mul] at hJ
      obtain ⟨s,hs,hs'⟩ := hf U hu (by omega)
      let V := peakSet S l L (f U) s H
      have hv : V.card ≤ c := hs'
      have hv' : V ⊆ S := Finset.filter_subset _ _
      have hvu : Disjoint U V := peakSet_disjoint
      refine ⟨U ∪ V,Finset.union_subset hu hv',?_,?_⟩
      · rw [Finset.card_union_of_disjoint hvu,Nat.succ_mul]
        omega
      have hfn := (h.degree (by omega : P.natDegree+U.card ≤ r) hne hu).2
      have hfg : (f U).natDegree + V.card ≤ r := by
        have hf' : (f U).natDegree ≤ P.natDegree+U.card :=
          natDegree_mul_le.trans (Nat.add_le_add_left (filterPoly_degree _ _) _)
        omega
      have hh := h.total_descent hfg hfn hc hs (H:=H) rfl
      have hz : f (U ∪ V) = f U * filterPoly V id := by
        simp only [f,filterPoly_union id hvu,mul_assoc]
      have ht := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hv) h.penalty) (Nat.cast_nonneg C.card)).trans hcost
      rw [hz,Nat.cast_succ]
      linarith only [hh,ht,he]
  obtain ⟨U,hu,hc',he⟩ := hi J le_rfl
  obtain ⟨hg,hgn⟩ := h.degree (by omega : P.natDegree+U.card ≤ r) hne hu
  have hl : C.card*(L*a-1) ≤ ∑ t ∈ C, peakExcess S l L (f U) t := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=C) (f:=fun _ => L*a-1) (g:=peakExcess S l L (f U))
      (fun t ht => (h.log_range hg hgn (hc _ ht)).1)
  linarith only [hl,he,hsteps]

end KacChapterSeven
