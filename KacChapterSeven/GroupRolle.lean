import KacChapterSeven.GroupFilters

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def groupEval (m L : ℝ) (x : Path) (n : ℕ) (z : ℝ) :=
  ∑ j ∈ Finset.range (n+1), x j * Real.exp (-L*z*(j/m))

theorem groupEval_eq (m L : ℝ) (x : Path) (n : ℕ) (t : ℝ) (hm : 0 < m) (hL : 0 < L) :
    groupEval m L x n (m*t/L) = kacLogCoordinateEval x n t := by
  rw [groupEval,kacLogCoordinateEval_eq_exp_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show -L*(m*t/L)*(j/m) = -t*j by field_simp]

theorem group_zero_witness {m : Path} {L : ℝ} {n M i d : ℕ} (hm : 0 < m i) (hL : 0 < L)
    (x : Path) (hd : 0 < d) (h : d ≤ realRootCount (kacPolynomial x n) (groupBand m L M i)) :
    orderedZeros x n d (L/m i) (L*groupLength M/m i) := by
  rw [groupBand_eq _ _ hm hL] at h
  exact group_root_witness _ _ _ _ _ hd h

theorem group_rolle {ι κ : Type} {m : Path} {L : ℝ} {n M i : ℕ} (hm : 0 < m i) (hL : 0 < L)
    (x : Path) (S : Finset ι) (p : ι → ℝ) (U : Finset κ) (q : κ → ℝ)
    (h : ∀ z ∈ Icc 1 (groupLength M),
      groupEval (m i) L (filterPath (m i) U q (filterPath (m i) S p x)) n z ≠ 0) :
    realRootCount (kacPolynomial x n) (groupBand m L M i) ≤ S.card+U.card := by
  by_contra! hc
  have hx := group_zero_witness hm hL x (by omega : 0 < S.card+U.card+1) hc
  have hs := filtered_zeros S p hm hx (by omega)
  obtain ⟨v,_,hi,hz⟩ := filtered_zeros U q hm hs (by omega)
  let j : Fin (S.card+U.card+1-S.card-U.card) := ⟨0,by omega⟩
  obtain ⟨hl,hr⟩ := hi j
  apply h (m i * v j / L)
  · rw [mem_Icc,le_div_iff₀ hL,div_le_iff₀ hL]
    rw [div_le_iff₀ hm] at hl
    rw [le_div_iff₀ hm] at hr
    constructor <;> linarith
  rw [groupEval_eq _ _ _ _ _ hm hL]
  exact hz _

theorem groupEval_expand {ι κ : Type} (m L z : ℝ) (x : Path) (n : ℕ)
    (S : Finset ι) (p : ι → ℝ) (U : Finset κ) (q : κ → ℝ) :
    groupEval m L (filterPath m U q (filterPath m S p x)) n z =
    ∑ j ∈ Finset.range (n+1), groupWeight S p (j/m) * groupWeight U q (j/m) *
      x j * Real.exp (-L*z*(j/m)) := by
  unfold groupEval filterPath
  apply Finset.sum_congr rfl
  intro j _
  ring

end KacChapterSeven
