import KacSecondMomentLimitSet.SeparatedCandidateCells
import KacSecondMomentLimitSet.CongruentCellCountTail

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

theorem gaussian_unit_candidate_value_count_tail
    (N J : ℕ) (a : ℝ) (u : Fin N → Fin J → ℝ)
    (hWithin : ∀ i b, u i b ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1))
    {A D ζ Λ T ε : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hN : (N : ℝ) ≤ A * T) (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ)
    (hSmall : (J : ℝ) * (4 * ε) ≤ Real.exp (-Λ)) :
    gaussianCoefficientMeasure.real {sample | ζ * T ≤
      (((univ : Finset (Fin N)).filter (fun i => ∃ j, |gaussianRegularProcess (u i j) sample| ≤ ε)).card : ℝ)} ≤
        64 * Real.exp (-(D * T)) := by
  have hh := congruent_cell_bad_count_exponential_bound N
    (fun i => {sample | ∃ j, |gaussianRegularProcess (u i j) sample| ≤ ε})
    (by norm_num : (0 : ℝ) ≤ 1) hΛ hT hN hRate (by
      intro m v hv hMod
      have hvNat : StrictMono (fun i => (v i).val) := fun i j hij => hv hij
      have hSep := congruent_unit_cells_separated (fun i => (v i).val) hvNat hMod a
        (fun i b => u (v i) b) (fun i b => hWithin (v i) b)
      have hProb := separated_candidate_value_cells_bound (fun i b => u (v i) b) hSep hε
      refine hProb.trans ?_
      calc
        _ ≤ (Real.exp (-Λ)) ^ m := pow_le_pow_left₀ (by positivity) hSmall m
        _ = 1 * Real.exp (-Λ * (m : ℝ)) := by rw [← Real.exp_nat_mul, one_mul]; congr 1; ring)
  simp only [one_mul, mul_one] at hh
  convert hh using 1
  congr 1
  ext sample
  simp only [Set.mem_setOf_eq]
  apply Iff.of_eq
  apply congrArg (fun S : Finset (Fin N) => ζ * T ≤ (S.card : ℝ))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_setOf_eq]

theorem gaussian_unit_candidate_jet_count_tail
    (N J : ℕ) (a : ℝ) (u : Fin N → Fin J → ℝ)
    (hWithin : ∀ i b, u i b ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1))
    {A D ζ Λ T ε : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hN : (N : ℝ) ≤ A * T) (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ)
    (hSmall : (J : ℝ) * (8 * ε ^ 2) ≤ Real.exp (-Λ)) :
    gaussianCoefficientMeasure.real {sample | ζ * T ≤
      (((univ : Finset (Fin N)).filter (fun i => ∃ j,
        |gaussianRegularProcess (u i j) sample| ≤ ε ∧ |gaussianRegularDeriv (u i j) sample| ≤ ε)).card : ℝ)} ≤
        64 * Real.exp (-(D * T)) := by
  have hh := congruent_cell_bad_count_exponential_bound N
    (fun i => {sample | ∃ j, |gaussianRegularProcess (u i j) sample| ≤ ε ∧ |gaussianRegularDeriv (u i j) sample| ≤ ε})
    (by norm_num : (0 : ℝ) ≤ 1) hΛ hT hN hRate (by
      intro m v hv hMod
      have hvNat : StrictMono (fun i => (v i).val) := fun i j hij => hv hij
      have hSep := congruent_unit_cells_separated (fun i => (v i).val) hvNat hMod a
        (fun i b => u (v i) b) (fun i b => hWithin (v i) b)
      have hProb := separated_candidate_jet_cells_bound (fun i b => u (v i) b) hSep hε
      refine hProb.trans ?_
      calc
        _ ≤ (Real.exp (-Λ)) ^ m := pow_le_pow_left₀ (by positivity) hSmall m
        _ = 1 * Real.exp (-Λ * (m : ℝ)) := by rw [← Real.exp_nat_mul, one_mul]; congr 1; ring)
  simp only [one_mul, mul_one] at hh
  convert hh using 1
  congr 1
  ext sample
  simp only [Set.mem_setOf_eq]
  apply Iff.of_eq
  apply congrArg (fun S : Finset (Fin N) => ζ * T ≤ (S.card : ℝ))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_setOf_eq]

end KacSecondMomentLimitSet
