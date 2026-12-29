import KacSecondMomentLimitSet.RegularProfileGapCover
import KacSecondMomentLimitSet.FiniteRootRegionAssembly
import KacLimitSet2611.KacSechIntervalCount

set_option autoImplicit false

open Polynomial Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem regular_profile_intervals_disjoint {A w L : ℝ} (hGap : L < w) (hw : 0 < w) (B : ℕ) :
    Pairwise (fun i j : Fin B => Disjoint
      (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))
      (Icc (Real.tanh (A+w*(j.val : ℝ))) (Real.tanh (A+w*(j.val : ℝ)+L)))) := by
  have hOrdered (i j : Fin B) (hij : i < j) : Disjoint
      (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))
      (Icc (Real.tanh (A+w*(j.val : ℝ))) (Real.tanh (A+w*(j.val : ℝ)+L))) := by
    have hIndex : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hij
    have hMul := mul_le_mul_of_nonneg_left hIndex hw.le
    have hEnd : A+w*(i.val : ℝ)+L < A+w*(j.val : ℝ) := by nlinarith only [hMul,hGap]
    have hTanh := real_tanh_strictMono hEnd
    apply Set.disjoint_left.mpr
    intro x hxI hxJ
    exact (not_le_of_gt hTanh) (hxJ.1.trans hxI.2)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hOrdered i j h
  · exact (hOrdered j i h).symm

set_option maxHeartbeats 3000000 in
theorem regular_profile_root_assembly {a A w L : ℝ} {B N : ℕ}
    (hA : a ≤ A) (hw : 0 < w) (hGap : L < w) (hB : 0 < B) (hN : 0 < N) :
    ∃ F : Finset (Fin N),
      (F.card : ℝ) ≤ A-a+4+(B : ℝ)*(w-L+2)+max 0 (a+(N : ℝ)-A-w*(B : ℝ)) ∧
      ∀ P : ℝ[X],
        (∑ i : Fin B, realRootCount P
          (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) ≤
          realRootCount P (Icc (Real.tanh A) (Real.tanh (A+w*(B : ℝ)))) ∧
        realRootCount P (Icc (Real.tanh a) (Real.tanh (a+(N : ℝ)))) ≤
          (∑ i : Fin B, realRootCount P
            (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) +
          ∑ j ∈ F, realRootCount P (Icc (Real.tanh (a+(j.val : ℝ))) (Real.tanh (a+(j.val : ℝ)+1))) := by
  obtain ⟨F,hF,hCover⟩ := regular_profile_gap_cover hA hw hGap.le hB hN
  refine ⟨F,hF,?_⟩
  intro P
  constructor
  · apply sum_real_root_count_le_of_disjoint P _ (regular_profile_intervals_disjoint hGap hw B)
    intro i x hx
    have hIndex : (i.val : ℝ)+1 ≤ (B : ℝ) := by exact_mod_cast i.isLt
    have hMul := mul_le_mul_of_nonneg_left hIndex hw.le
    have hLeft : A ≤ A+w*(i.val : ℝ) := le_add_of_nonneg_right (mul_nonneg hw.le (Nat.cast_nonneg _))
    have hRight : A+w*(i.val : ℝ)+L ≤ A+w*(B : ℝ) := by nlinarith only [hMul,hGap]
    exact ⟨(real_tanh_strictMono.monotone hLeft).trans hx.1,hx.2.trans (real_tanh_strictMono.monotone hRight)⟩
  · apply real_root_count_le_two_region_sums P _ F _
    intro x hx
    rw [←real_tanh_image_Icc] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    rcases hCover u hu with ⟨i,hi⟩ | ⟨j,hj,hu⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i,real_tanh_strictMono.monotone hi.1,real_tanh_strictMono.monotone hi.2⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,real_tanh_strictMono.monotone hu.1,real_tanh_strictMono.monotone hu.2⟩⟩)

end KacSecondMomentLimitSet
