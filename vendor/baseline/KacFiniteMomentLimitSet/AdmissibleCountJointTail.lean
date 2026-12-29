import KacFiniteMomentLimitSet.VariableThresholdWitness
import KacFiniteMomentLimitSet.ThresholdErasure
import KacFiniteMomentLimitSet.ThresholdAssignmentUnion

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem measureReal_count_excess_le_of_admissible_thresholds
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {C : ℕ}
    (b : ι → ℕ) (hb : ∀ i, b i ≤ C) (X : ι → Ω → ℕ) (G : Set Ω)
    (p : ι → ℕ → Ω → Prop) {A : ℝ} (hA : 0 < A)
    (hBad : ∀ ω ∈ G, ∀ z : ι → Fin (C + 1), (∀ i, z i = 0 ∨ b i ≤ (z i).val) →
      (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => ¬p i (z i).val ω), ((z i).val : ℝ)) ≤ (C : ℝ) / 2)
    (hTail : ∀ z : ι → Fin (C + 1), (∀ i, z i = 0 ∨ b i ≤ (z i).val) →
      P.real {ω | ω ∈ G ∧ (∀ i, (z i).val ≤ X i ω) ∧ (∀ i, 0 < (z i).val → p i (z i).val ω)} ≤
        Real.exp (-(A * ∑ i, ((z i).val : ℝ)))) :
    P.real (G ∩ {ω | C + (∑ i, b i) ≤ ∑ i, X i ω}) ≤
      Real.exp (-(A / 2 * ((C / 2 : ℕ) : ℝ))) * ((1 - Real.exp (-(A / 2)))⁻¹) ^ Fintype.card ι := by
  classical
  let E (w : ι → Fin (C + 1)) : Set Ω :=
    if (∀ i, w i = 0 ∨ b i ≤ (w i).val) then
      {ω | ω ∈ G ∧ (∀ i, (w i).val ≤ X i ω) ∧ (∀ i, 0 < (w i).val → p i (w i).val ω)}
    else ∅
  have hEach (w : ι → Fin (C + 1)) : P.real (E w) ≤ Real.exp (-(A * ∑ i, ((w i).val : ℝ))) := by
    by_cases hw : ∀ i, w i = 0 ∨ b i ≤ (w i).val
    · simpa only [E, if_pos hw] using hTail w hw
    · simp only [E, if_neg hw, measureReal_empty]
      exact (Real.exp_pos _).le
  have hSub : G ∩ {ω | C + (∑ i, b i) ≤ ∑ i, X i ω} ⊆
      ⋃ w : ι → Fin (C + 1), if C / 2 ≤ ∑ i, (w i).val then E w else ∅ := by
    intro ω hω
    obtain ⟨z, hz, hZX, hZS⟩ := exists_variable_capped_thresholds_with_large_sum b (fun i => X i ω) hb hω.2
    have hMass : (C : ℝ) / 2 + (C : ℝ) / 2 ≤ ∑ i, ((z i).val : ℝ) := by
      have hCast : (C : ℝ) ≤ ∑ i, ((z i).val : ℝ) := by exact_mod_cast hZS
      linarith only [hCast]
    obtain ⟨w, hwZero, hwLe, hwP, hwMass⟩ := threshold_erasure_retains_mass z
      (fun i => p i (z i).val ω) hMass (hBad ω hω.1 z hz)
    have hwBaseline (i : ι) : w i = 0 ∨ b i ≤ (w i).val := by
      rcases hwZero i with hZero | hSame
      · exact Or.inl hZero
      · rw [hSame]
        exact hz i
    have hwX (i : ι) : (w i).val ≤ X i ω := (hwLe i).trans (hZX i)
    have hwAdmissible (i : ι) (hi : 0 < (w i).val) : p i (w i).val ω := by
      rcases hwZero i with hZero | hSame
      · rw [hZero, Fin.val_zero] at hi
        omega
      · rw [hSame]
        exact hwP i hi
    have hFloorNat : 2 * (C / 2) ≤ C := by omega
    have hFloor : ((C / 2 : ℕ) : ℝ) ≤ (C : ℝ) / 2 := by
      have hCast : (2 : ℝ) * ((C / 2 : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hFloorNat
      linarith only [hCast]
    have hwSum : C / 2 ≤ ∑ i, (w i).val := by exact_mod_cast hFloor.trans hwMass
    apply Set.mem_iUnion.mpr
    refine ⟨w, ?_⟩
    rw [if_pos hwSum]
    dsimp only [E]
    rw [if_pos hwBaseline]
    exact ⟨hω.1, hwX, hwAdmissible⟩
  exact (measureReal_mono hSub).trans (measureReal_threshold_assignment_union_le hA E hEach)

end KacFiniteMomentLimitSet
