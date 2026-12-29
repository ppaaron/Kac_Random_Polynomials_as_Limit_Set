import KacChapterSeven.GapApproximation
import KacLimitSet2611.SechFeatureDeriv
import KacFiniteMomentLimitSet.SparseTransitionSet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def FewTerms (f : ℝ → ℝ) (M : ℕ) : Prop :=
  ∃ d ≤ M, ∃ (c : Fin d → ℝ) (r : Fin d → ℕ),
    f = fun u => ∑ i, c i * sechFeature (r i) u

theorem few_terms_of_support (x y : Path) (d : ℕ) (S : Finset ℕ)
    (h : ∀ j ≤ d, j ∉ S → x j = y j) :
    FewTerms (kacSechEval x d - kacSechEval y d) S.card := by
  let s := S ∩ Finset.range (d+1)
  let r := fun i => (s.equivFin.symm i).val
  refine ⟨s.card,Finset.card_le_card Finset.inter_subset_left,
    fun i => x (r i) - y (r i),r,?_⟩
  funext u
  let f := fun j => (x j - y j) * sechFeature j u
  have he : (∑ j ∈ s, f j) = ∑ j ∈ Finset.range (d+1), f j := by
    refine Finset.sum_subset Finset.inter_subset_right ?_
    intro j hj hn
    have hh := h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      (fun hv => hn (Finset.mem_inter.mpr ⟨hv,hj⟩))
    simp [f,hh]
  have h₁ : (∑ i : Fin s.card, f (r i)) = ∑ j ∈ s, f j := by
    rw [Finset.sum_subtype s (p:=fun j => j ∈ s) (fun _ => Iff.rfl)]
    exact Fintype.sum_equiv s.equivFin.symm _ _ (fun _ => rfl)
  change _ = ∑ i : Fin s.card, f (r i)
  rw [h₁,he,Pi.sub_apply,kacSechEval,kacSechEval,kacEval,kacEval,
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold f sechFeature
  ring

theorem residual_support {m b : Path} {L H : ℝ} {n k : ℕ} {w : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hH : 0 ≤ H)
    (hv : validMarks (byLayer w)) (ha : w ∉ advanceFailure m n 5)
    (hn : 0 < n) (hl : liveGap L H n k) (s : Bool) :
    FewTerms (gapResidual m b L H n k s w) (totalOutliers L H 5 m n w k).card := by
  let S := (totalOutliers L H 5 m n w k).image Prod.snd
  have he : ∀ j ≤ gapDegree L H n k, j ∉ S →
      signedFull m b k s w j = signedPrefix m b k s w j := by
    intro j hj hs
    have hj' := (Nat.succ_le_succ hj).trans_eq (gapDegree_succ hL hH hl)
    have hjn := hj'.trans (rightCut_le hn hH k)
    have ht : Real.log ((j:ℝ)+1) + H/2 ≤ clipRight L n k := by
      rw [←le_sub_iff_add_le,Real.log_le_iff_le_exp (by positivity)]
      exact (show (j:ℝ)+1 ≤ rightCut L H n k by exact_mod_cast hj').trans
        (Nat.floor_le (Real.exp_pos _).le)
    have hh : ∀ i ≥ firstLayer (k+1), ((w j).2 i).1 = 0 := by
      intro i hi
      apply (hv i j).1.resolve_right
      intro hh
      apply hs
      refine Finset.mem_image.mpr ⟨(i,j),?_,rfl⟩
      apply (mem_totalOutliers hp hL hH hv ha).mpr
      refine ⟨by dsimp; omega,hh,?_,ht⟩
      have hm := sixty_mono hp hL hi
      rw [cluster_time_eq hp] at hm
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hm)).mpr hm
    rw [signedFull,byDegree,completeMarks_agree b _ hh,signedPrefix,gapVar,mul_div_assoc]
  obtain ⟨d,hd,hx⟩ := few_terms_of_support _ _ _ S he
  exact ⟨d,hd.trans Finset.card_image_le,hx⟩

end KacChapterSeven
