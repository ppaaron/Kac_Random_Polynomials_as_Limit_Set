import KacSecondMomentLimitSet.GaussianUnitCandidateCounts
import KacLimitSet2611.GaussianPartitionBadCells

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_unit_endpoint_test_count_tail (N : ℕ) (a : ℝ)
    {A D ζ Λ T δ : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hN : (N : ℝ) ≤ A * T) (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ)
    (hSmall : 2 * (4 * δ) ≤ Real.exp (-Λ)) :
    gaussianCoefficientMeasure.real {sample | ζ * T ≤
      (finiteCandidateCellCount (fun i : Fin N => gaussianEndpointCellBad (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) δ) sample : ℝ)} ≤
        64 * Real.exp (-(D * T)) := by
  classical
  let u (i : Fin N) (b : Fin 2) := endpointCandidateSite (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) b
  have hWithin (i : Fin N) (b : Fin 2) : u i b ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) := by
    dsimp only [u, endpointCandidateSite]
    split_ifs <;> constructor <;> linarith
  have hh := gaussian_unit_candidate_value_count_tail N 2 a u hWithin hΛ hT hδ hN hRate (by simpa only [Nat.cast_ofNat] using hSmall)
  convert hh using 1
  congr 1
  ext sample
  simp only [Set.mem_setOf_eq, finiteCandidateCellCount]
  apply Iff.of_eq
  apply congrArg (fun S : Finset (Fin N) => ζ * T ≤ (S.card : ℝ))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, gaussianEndpointCellBad, Set.mem_setOf_eq, u]

theorem gaussian_unit_grid_jet_test_count_tail (N m : ℕ) (a : ℝ)
    {A D ζ Λ T δ : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hN : (N : ℝ) ≤ A * T) (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ)
    (hSmall : ((m : ℝ) + 2) * (8 * (2 * δ) ^ 2) ≤ Real.exp (-Λ)) :
    gaussianCoefficientMeasure.real {sample | ζ * T ≤
      (finiteCandidateCellCount (fun i : Fin N => gaussianGridJetCellBad (a + (i.val : ℝ)) m δ) sample : ℝ)} ≤
        64 * Real.exp (-(D * T)) := by
  classical
  let u (i : Fin N) (b : Fin (m + 2)) := unitGridPoint (a + (i.val : ℝ)) m b
  have hWithin (i : Fin N) (b : Fin (m + 2)) : u i b ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) :=
    unitGridPoint_mem _ _ _
  have hh := gaussian_unit_candidate_jet_count_tail N (m + 2) a u hWithin hΛ hT
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ) hN hRate (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hSmall)
  convert hh using 1
  congr 1
  ext sample
  simp only [Set.mem_setOf_eq, finiteCandidateCellCount]
  apply Iff.of_eq
  apply congrArg (fun S : Finset (Fin N) => ζ * T ≤ (S.card : ℝ))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, gaussianGridJetCellBad, Set.mem_setOf_eq, u]

end KacSecondMomentLimitSet
