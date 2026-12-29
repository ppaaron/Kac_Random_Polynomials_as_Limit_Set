import KacChapterSeven.RaceMoment

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem win_strict {s : Finset ℕ} {w x : Path} (hw : ∀ i, 0 < w i)
    {i j : ℕ} (hi : i ∈ s) (hne : i ≠ j) (h : x ∈ raceWin s w j) :
    x j / w j < x i / w i := by
  rw [lt_div_iff₀ (hw i),mul_comm]
  exact h i (Finset.mem_erase.mpr ⟨hne,hi⟩)

theorem win_disjoint (s : Finset ℕ) {w : Path} (hw : ∀ i, 0 < w i) :
    (s : Set ℕ).PairwiseDisjoint (raceWin s w) := by
  intro i hi j hj hij
  exact Set.disjoint_left.mpr (fun _ h₁ h₂ =>
    (win_strict hw hi hij h₂).not_ge (win_strict hw hj hij.symm h₁).le)

theorem winner_ae {s : Finset ℕ} (hs : s.Nonempty) {w : Path} (hw : ∀ i, 0 < w i) :
    ∀ᵐ x ∂clocks, ∃ j ∈ s, x ∈ raceWin s w j := by
  let A := ⋃ j ∈ s, raceWin s w j
  have hm : MeasurableSet A := MeasurableSet.iUnion (fun j =>
    MeasurableSet.iUnion (fun _ => raceWin_meas _ _ _))
  have hu : clocks.real A = 1 := by
    unfold A
    rw [measureReal_biUnion_finset (win_disjoint s hw)
      (fun j _ => raceWin_meas _ _ _)]
    obtain ⟨i,hi⟩ := hs
    rw [Finset.sum_congr rfl (fun _ hj => win_prob hw hj),←Finset.sum_div,
      div_self (race_sum_pos hw hi).ne']
  have he : ∀ᵐ x ∂clocks, x ∈ A := by
    apply ae_iff.mpr
    change clocks Aᶜ = 0
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [measureReal_compl hm,probReal_univ,hu,sub_self]
  filter_upwards [he] with x h
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp h
  exact ⟨j,hj,hx⟩

def mixedRates (w v : Path) (j : ℕ) : Path :=
  fun i => if i ≤ j then w i else (w j / v j)*v i

theorem joint_winner_le {s : Finset ℕ} {w v : Path} (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) {j : ℕ} (hj : j ∈ s) :
    clocks.real (raceWin s w j ∩ raceWin s v j) ≤ w j / ∑ i ∈ s, mixedRates w v j i := by
  have hp (i : ℕ) : 0 < mixedRates w v j i := by
    unfold mixedRates
    split_ifs
    · exact hw i
    · exact mul_pos (div_pos (hw j) (hv j)) (hv i)
  have h₁ : mixedRates w v j j = w j := if_pos le_rfl
  apply le_trans _ ((win_prob hp hj).trans (by rw [h₁])).le
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨hh,h⟩ i hi
  rw [h₁,mixedRates]
  split_ifs
  · exact hh i hi
  · have hj' := hw j
    rw [show w j/v j*v i*(x j/w j) = v i*(x j/v j) by field_simp]
    exact h i hi

end KacChapterSeven
