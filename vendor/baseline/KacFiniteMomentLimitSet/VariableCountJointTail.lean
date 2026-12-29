import KacFiniteMomentLimitSet.VariableThresholdWitness
import KacFiniteMomentLimitSet.ExponentialThresholdSum

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem measureReal_variable_sum_count_tail_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℕ}
    (h₀ : ι → ℕ) (hT : ∀ i, h₀ i ≤ T) (X : ι → Ω → ℕ) (G : Set Ω)
    {A : ℝ} (hA : 0 < A)
    (hTail : ∀ z : ι → Fin (T + 1), (∀ i, z i = 0 ∨ h₀ i ≤ (z i).val) →
      P.real (G ∩ {ω | ∀ i, (z i).val ≤ X i ω}) ≤ Real.exp (-(A * ∑ i, ((z i).val : ℝ)))) :
    P.real (G ∩ {ω | T + (∑ i, h₀ i) ≤ ∑ i, X i ω}) ≤
      Real.exp (-(A / 2 * (T : ℝ))) *
        ((1 - Real.exp (-(A / 2)))⁻¹) ^ Fintype.card ι := by
  classical
  let E (z : ι → Fin (T + 1)) :=
    if (∀ i, z i = 0 ∨ h₀ i ≤ (z i).val) ∧ T ≤ ∑ i, (z i).val then
      G ∩ {ω | ∀ i, (z i).val ≤ X i ω}
    else ∅
  have hSub : G ∩ {ω | T + (∑ i, h₀ i) ≤ ∑ i, X i ω} ⊆ ⋃ z, E z := by
    intro ω hω
    obtain ⟨z, hz, hZX, hZS⟩ := exists_variable_capped_thresholds_with_large_sum h₀ (fun i => X i ω) hT hω.2
    apply Set.mem_iUnion.mpr
    refine ⟨z, ?_⟩
    dsimp only [E]
    rw [if_pos ⟨hz, hZS⟩]
    exact ⟨hω.1, hZX⟩
  have hEach (z : ι → Fin (T + 1)) : P.real (E z) ≤
      Real.exp (-(A / 2 * (T : ℝ))) * Real.exp (-(A / 2 * ∑ i, ((z i).val : ℝ))) := by
    by_cases hz : (∀ i, z i = 0 ∨ h₀ i ≤ (z i).val) ∧ T ≤ ∑ i, (z i).val
    · dsimp only [E]
      rw [if_pos hz]
      refine (hTail z hz.1).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hSum : (T : ℝ) ≤ ∑ i, ((z i).val : ℝ) := by exact_mod_cast hz.2
      have hMul := mul_le_mul_of_nonneg_left hSum hA.le
      nlinarith only [hMul]
    · dsimp only [E]
      rw [if_neg hz, measureReal_empty]
      positivity
  calc
    _ ≤ P.real (⋃ z, E z) := measureReal_mono hSub
    _ ≤ ∑ z, P.real (E z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ z : ι → Fin (T + 1), Real.exp (-(A / 2 * (T : ℝ))) *
        Real.exp (-(A / 2 * ∑ i, ((z i).val : ℝ))) := Finset.sum_le_sum (fun z _ => hEach z)
    _ = Real.exp (-(A / 2 * (T : ℝ))) *
        ∑ z : ι → Fin (T + 1), Real.exp (-(A / 2 * ∑ i, ((z i).val : ℝ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finite_exponential_threshold_assignment_sum_le (show 0 < A / 2 by positivity) T) (Real.exp_pos _).le

end KacFiniteMomentLimitSet
