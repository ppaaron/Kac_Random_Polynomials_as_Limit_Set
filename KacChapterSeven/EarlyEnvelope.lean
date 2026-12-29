import KacChapterSeven.EarlyPrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def scaleHeight (m b : Path) (j : ℕ) :=
  scaleSD m b ((j:ℝ)+1)*√((j:ℝ)+1)

theorem early_envelope {m b : Path} {L : ℝ} {w : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hv : validMarks (byLayer w)) (N j : ℕ) :
    |earlyPart m b N w j| ≤ 2*scaleHeight m b j *
      Real.exp (earlyPrice m L N w j) * earlyPrice m L N w j := by
  let c (i : ℕ) := (L+1)*(leadWeight m 0 (i,j)*flagAt (i,j) w)
  have hc (i : ℕ) : 0 ≤ c i := mul_nonneg (by linarith) (lead_single_nonneg hv _ _ _)
  have he : earlyPrice m L N w j = ∑ i ∈ Finset.range N, c i := Finset.mul_sum _ _ _
  let D := 2*scaleHeight m b j * Real.exp (earlyPrice m L N w j)
  have hs := scaleSD_pos (all_scales hp (by linarith)) b ((j:ℝ)+1)
  have hD : 0 ≤ D := by unfold D scaleHeight; positivity
  have hsub : Finset.Ico (localCut m j) N ⊆ Finset.range N :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=D*∑ i ∈ Finset.Ico (localCut m j) N, c i)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h₀ := (Finset.mem_Ico.mp hi).1
    have hci : c i ≤ earlyPrice m L N w j :=
      he.symm ▸ Finset.single_le_sum (f:=c) (fun _ _ => hc _) (hsub hi)
    have hflag : flagAt (i,j) w = 0 ∨ flagAt (i,j) w = 1 := (hv i j).1
    have hu : ((w j).2 i).2 ∈ Icc (1:ℝ) 2 := (hv i j).2
    change |b i * flagAt (i,j) w * ((w j).2 i).2| ≤ _
    rcases hflag with hz | hz
    · rw [hz,mul_zero,zero_mul,abs_zero]
      exact mul_nonneg hD (hc _)
    have hdist : 0 ≤ leadDistance m i j := sub_nonneg.mpr (Real.log_le_log (by positivity)
      ((layerCut_upper hp hL _).le.trans (sixty_mono hp hL h₀)))
    have hce : c i = (L+1)*(1+leadDistance m i j) := by
      unfold c
      rw [leadWeight,if_pos hdist,hz,mul_one]
    have hcl : 1 ≤ c i := by
      rw [hce]
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    rw [hz,mul_one,abs_mul,abs_of_pos (by linarith [hu.1] : 0 < ((w j).2 i).2)]
    apply le_trans _ (le_mul_of_one_le_right hD hcl)
    rw [hce] at hci
    have hi' := (early_growth hp hL h₀).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hci) (by positivity))
    apply (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_right hi' (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_of_eq (by unfold D scaleHeight; ring)
  · exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hc i)).trans_eq he.symm) hD

end KacChapterSeven
