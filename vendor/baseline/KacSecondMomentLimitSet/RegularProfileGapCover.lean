import KacSecondMomentLimitSet.VariableBandGridCover
import KacFiniteMomentLimitSet.FiniteIntervalRootCover

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem regular_profile_gap_cover {a A w L : ℝ} {B N : ℕ}
    (hA : a ≤ A) (hw : 0 < w) (hWidth : L ≤ w) (hB : 0 < B) (hN : 0 < N) :
    ∃ F : Finset (Fin N),
      (F.card : ℝ) ≤ A-a+4+(B : ℝ)*(w-L+2)+max 0 (a+(N : ℝ)-A-w*(B : ℝ)) ∧
      ∀ x ∈ Icc a (a+(N : ℝ)),
        (∃ i : Fin B, x ∈ Icc (A+w*(i.val : ℝ)) (A+w*(i.val : ℝ)+L)) ∨
        ∃ j ∈ F, x ∈ Icc (a+(j.val : ℝ)) (a+(j.val : ℝ)+1) := by
  classical
  let lo : Fin B ⊕ Bool → ℝ := Sum.elim (fun i => A+w*(i.val : ℝ)+L)
    (fun t => if t then A+w*(B : ℝ) else a)
  let hi : Fin B ⊕ Bool → ℝ := Sum.elim (fun i => A+w*((i.val : ℝ)+1))
    (fun t => if t then max (A+w*(B : ℝ)) (a+(N : ℝ)) else A)
  have hIntervals (i : Fin B ⊕ Bool) : lo i ≤ hi i := by
    cases i with
    | inl i => dsimp only [lo,hi,Sum.elim_inl]; nlinarith only [hWidth]
    | inr t => cases t <;> simp only [lo,hi,Sum.elim_inr,Bool.false_eq_true,↓reduceIte]
               · exact hA
               · exact le_max_left _ _
  let F := indexedBandCells (univ : Finset (Fin B ⊕ Bool)) lo hi N a 1
  have hCard := indexed_band_cells_card_bound (univ : Finset (Fin B ⊕ Bool)) lo hi N a 1
    (by norm_num) (fun i hi => hIntervals i)
  have hTail : max (A+w*(B : ℝ)) (a+(N : ℝ))-(A+w*(B : ℝ)) = max 0 (a+(N : ℝ)-A-w*(B : ℝ)) := by
    by_cases h : A+w*(B : ℝ) ≤ a+(N : ℝ)
    · rw [max_eq_right h,max_eq_right (by linarith only [h])]
      ring
    · have hh := le_of_not_ge h
      rw [max_eq_left hh,max_eq_left (by linarith only [hh])]
      ring
  have hSum : (∑ i : Fin B ⊕ Bool, ((hi i-lo i)/1+2)) =
      A-a+4+(B : ℝ)*(w-L+2)+max 0 (a+(N : ℝ)-A-w*(B : ℝ)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    have hInternal : (∑ i : Fin B, ((hi (.inl i)-lo (.inl i))/1+2)) = (B : ℝ)*(w-L+2) := by
      calc
        _ = ∑ _i : Fin B, (w-L+2) := by apply sum_congr rfl; intro i hi'; dsimp only [lo,hi,Sum.elim_inl]; ring
        _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [hInternal]
    dsimp only [lo,hi,Sum.elim_inr]
    simp only [Bool.false_eq_true,↓reduceIte,div_one]
    rw [hTail]
    ring
  refine ⟨F,?_,?_⟩
  · exact hCard.trans_eq hSum
  · intro x hx
    have hGap : (∃ i : Fin B, x ∈ Icc (A+w*(i.val : ℝ)) (A+w*(i.val : ℝ)+L)) ∨
        ∃ i : Fin B ⊕ Bool, x ∈ Icc (lo i) (hi i) := by
      by_cases hHead : x ≤ A
      · exact Or.inr ⟨.inr false,hx.1,hHead⟩
      by_cases hTailX : A+w*(B : ℝ) ≤ x
      · exact Or.inr ⟨.inr true,hTailX,hx.2.trans (le_max_right _ _)⟩
      have hMain : x ∈ Icc A (A+w*(B : ℝ)) := ⟨(le_of_not_ge hHead),(le_of_not_ge hTailX)⟩
      obtain ⟨i,hiX⟩ := equally_spaced_intervals_cover hw hB hMain
      dsimp only [realIntervalCellLeft] at hiX
      by_cases hCore : x ≤ A+w*(i.val : ℝ)+L
      · exact Or.inl ⟨i,hiX.1,hCore⟩
      · exact Or.inr ⟨.inl i,(le_of_not_ge hCore),by dsimp only [hi,Sum.elim_inl]; nlinarith only [hiX.2]⟩
    rcases hGap with hCore | ⟨i,hiX⟩
    · exact Or.inl hCore
    · obtain ⟨j,hj⟩ := equally_spaced_intervals_cover (by norm_num : (0 : ℝ) < 1) hN
        (show x ∈ Icc a (a+1*(N : ℝ)) by simpa only [one_mul] using hx)
      have hMem := cell_meeting_indexed_band_mem (S := (univ : Finset (Fin B ⊕ Bool))) (mem_univ i) hj hiX
      exact Or.inr ⟨j,hMem,by simpa only [realIntervalCellLeft,one_mul] using hj⟩

end KacSecondMomentLimitSet
