import KacSecondMomentLimitSet.SeparatedGaussianValues

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem finite_candidate_choice_union_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m L : ℕ} (E : Fin m → Fin L → Set Ω) (B : ℝ)
    (hEach : ∀ v : Fin m → Fin L, μ.real {sample | ∀ i, sample ∈ E i (v i)} ≤ B) :
    μ.real {sample | ∀ i, ∃ j, sample ∈ E i j} ≤ (L : ℝ) ^ m * B := by
  classical
  have hSet : {sample | ∀ i, ∃ j, sample ∈ E i j} =
      ⋃ v : Fin m → Fin L, {sample | ∀ i, sample ∈ E i (v i)} := by
    ext sample
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact Classical.skolem
  rw [hSet]
  calc
    _ ≤ ∑ v : Fin m → Fin L, μ.real {sample | ∀ i, sample ∈ E i (v i)} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _v : Fin m → Fin L, B := sum_le_sum (fun v _ => hEach v)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

theorem separated_candidate_value_cells_bound {m L : ℕ} (u : Fin m → Fin L → ℝ)
    (hSep : ∀ i j a b, 32 * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i a - u j b|)
    {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianCoefficientMeasure.real {sample | ∀ i, ∃ j, |gaussianRegularProcess (u i j) sample| ≤ ε} ≤
      ((L : ℝ) * (4 * ε)) ^ m := by
  have hh := finite_candidate_choice_union_bound
    (fun i j => {sample | |gaussianRegularProcess (u i j) sample| ≤ ε}) ((4 * ε) ^ m)
    (fun v => gaussian_fixed_separated_values_small_box (fun i => u i (v i))
      (fun i j => hSep i j (v i) (v j)) hε)
  exact hh.trans_eq (mul_pow _ _ _).symm

theorem separated_candidate_jet_cells_bound {m L : ℕ} (u : Fin m → Fin L → ℝ)
    (hSep : ∀ i j a b, 32 * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i a - u j b|)
    {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianCoefficientMeasure.real {sample | ∀ i, ∃ j,
      |gaussianRegularProcess (u i j) sample| ≤ ε ∧ |gaussianRegularDeriv (u i j) sample| ≤ ε} ≤
      ((L : ℝ) * (8 * ε ^ 2)) ^ m := by
  have hh := finite_candidate_choice_union_bound
    (fun i j => {sample | |gaussianRegularProcess (u i j) sample| ≤ ε ∧ |gaussianRegularDeriv (u i j) sample| ≤ ε})
    ((8 * ε ^ 2) ^ m)
    (fun v => gaussian_fixed_separated_jets_small_box (fun i => u i (v i))
      (fun i j => hSep i j (v i) (v j)) hε)
  exact hh.trans_eq (mul_pow _ _ _).symm

end KacSecondMomentLimitSet
