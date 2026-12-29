import KacLimitSet2611.FiniteCountJointTail

set_option autoImplicit false

/-! Combinatorial aggregation for B.7 and B.9. Summing exponentially
weighted threshold assignments gives 2^J rather than (T+1)^J. This
does not assume independence of local root-count events. -/

open MeasureTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem half_geometric_partial_sum (n : ℕ) :
    (∑ k ∈ range n, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem finite_exponential_sum_le_two {θ : ℝ} (hθ : 1 ≤ θ) (T : ℕ) :
    (∑ k : Fin (T + 1), Real.exp (-(θ * (k.val : ℝ)))) ≤ 2 := by
  have hE : 2 ≤ Real.exp θ := by linarith only [Real.add_one_le_exp θ, hθ]
  have hr : Real.exp (-θ) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos θ)).mpr
    linarith
  have he (k : ℕ) : Real.exp (-(θ * (k : ℝ))) = Real.exp (-θ) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum : (∑ k : Fin (T + 1), Real.exp (-(θ * (k.val : ℝ)))) =
      ∑ k ∈ range (T + 1), Real.exp (-(θ * (k : ℝ))) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (-(θ * (k : ℝ)))) (T + 1)
  rw [hsum]
  calc
    _ ≤ ∑ k ∈ range (T + 1), (1 / 2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      rw [he k]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hr k
    _ ≤ 2 := by
      rw [half_geometric_partial_sum]
      have h := pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (T + 1)
      linarith

/-- Joint exponential tails for every selected threshold family imply an
exponential tail for the sum, with only 2^J as combinatorial overhead. -/
theorem measure_sum_count_tail_of_joint_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {J h₀ T : ℕ} (hT : h₀ ≤ T) (X : Fin J → Ω → ℕ) (G : Set Ω)
    {θ : ℝ} (hθ : 1 ≤ θ)
    (htail : ∀ z : Fin J → Fin (T + 1), (∀ i, z i = 0 ∨ h₀ ≤ (z i).val) →
      P.real (G ∩ {ω | ∀ i, (z i).val ≤ X i ω}) ≤
        Real.exp (-(2 * θ * (∑ i, ((z i).val : ℝ))))) :
    P.real (G ∩ {ω | T + J * h₀ ≤ ∑ i, X i ω}) ≤
      2 ^ J * Real.exp (-(θ * (T : ℝ))) := by
  classical
  let E (z : Fin J → Fin (T + 1)) :=
    if (∀ i, z i = 0 ∨ h₀ ≤ (z i).val) ∧ T ≤ ∑ i, (z i).val
    then G ∩ {ω | ∀ i, (z i).val ≤ X i ω} else ∅
  have hsub : G ∩ {ω | T + J * h₀ ≤ ∑ i, X i ω} ⊆ ⋃ z, E z := by
    intro ω hω
    obtain ⟨z, hz, hX, hS⟩ := KacLimitSet2611.exists_capped_thresholds_with_large_sum hT _ hω.2
    refine mem_iUnion.mpr ⟨z, ?_⟩
    dsimp only [E]
    rw [if_pos ⟨hz, hS⟩]
    exact ⟨hω.1, hX⟩
  have he (z : Fin J → Fin (T + 1)) :
      Real.exp (-(θ * ∑ i, ((z i).val : ℝ))) =
        ∏ i, Real.exp (-(θ * ((z i).val : ℝ))) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  have hEach (z : Fin J → Fin (T + 1)) :
      P.real (E z) ≤ Real.exp (-(θ * (T : ℝ))) *
        ∏ i, Real.exp (-(θ * ((z i).val : ℝ))) := by
    by_cases hz : (∀ i, z i = 0 ∨ h₀ ≤ (z i).val) ∧ T ≤ ∑ i, (z i).val
    · dsimp only [E]
      rw [if_pos hz, ← he, ← Real.exp_add]
      have hs : (T : ℝ) ≤ ∑ i, ((z i).val : ℝ) := by exact_mod_cast hz.2
      exact (htail z hz.1).trans (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ θ by linarith)]))
    · dsimp only [E]
      rw [if_neg hz, measureReal_empty]
      positivity
  have hFactor :
      (∑ z : Fin J → Fin (T + 1), ∏ i, Real.exp (-(θ * ((z i).val : ℝ)))) =
        ∏ _i : Fin J, ∑ k : Fin (T + 1), Real.exp (-(θ * (k.val : ℝ))) :=
    (Fintype.prod_sum (fun (_i : Fin J) (k : Fin (T + 1)) =>
      Real.exp (-(θ * (k.val : ℝ))))).symm
  calc
    _ ≤ P.real (⋃ z, E z) := measureReal_mono hsub
    _ ≤ ∑ z, P.real (E z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ z : Fin J → Fin (T + 1), Real.exp (-(θ * (T : ℝ))) *
        ∏ i, Real.exp (-(θ * ((z i).val : ℝ))) := Finset.sum_le_sum (fun z _ => hEach z)
    _ = Real.exp (-(θ * (T : ℝ))) *
        ∏ _i : Fin J, ∑ k : Fin (T + 1), Real.exp (-(θ * (k.val : ℝ))) := by
      rw [← Finset.mul_sum, hFactor]
    _ ≤ Real.exp (-(θ * (T : ℝ))) * 2 ^ J := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
        (finite_exponential_sum_le_two hθ T) J
    _ = _ := mul_comm _ _

end KacFiniteMomentLimitSet
