import KacSecondMomentLimitSet.FiniteSubsetExponentialUnion
import KacLimitSet2611.GaussianCandidateCellCounts

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

theorem finite_family_bad_count_exponential_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] (F : Finset ι) (E : ι → Set Ω)
    {A C D ζ Λ T : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hT : 0 ≤ T)
    (hCard : (F.card : ℝ) ≤ A * T) (hRate : D + A * Real.log 2 ≤ Λ * ζ)
    (hEach : ∀ S ⊆ F, P.real {sample | ∀ i ∈ S, sample ∈ E i} ≤ C * Real.exp (-Λ * S.card)) :
    P.real {sample | ζ * T ≤ ((F.filter (fun i => sample ∈ E i)).card : ℝ)} ≤
      C * Real.exp (-(D * T)) := by
  classical
  let H (S : Finset ι) : Set Ω :=
    if ζ * T ≤ (S.card : ℝ) then {sample | ∀ i ∈ S, sample ∈ E i} else ∅
  have hBound : ∀ S ⊆ F, (S.card : ℝ) ≤ A * T →
      P.real (H S) ≤ C * Real.exp (-((D + A * Real.log 2) * T)) := by
    intro S hSF _hS
    by_cases hLarge : ζ * T ≤ (S.card : ℝ)
    · change P.real (if ζ * T ≤ (S.card : ℝ) then {sample | ∀ i ∈ S, sample ∈ E i} else ∅) ≤ _
      rw [if_pos hLarge]
      refine (hEach S hSF).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
      have h1 := mul_le_mul_of_nonneg_left hLarge hΛ
      have h2 := mul_le_mul_of_nonneg_right hRate hT
      nlinarith only [h1, h2]
    · simp only [H, if_neg hLarge, measureReal_empty]
      positivity
  have hUnion := finite_subset_exponential_union_bound F H hC hCard hBound
  refine (measureReal_mono ?_).trans hUnion
  intro sample hSample
  let S := F.filter (fun i => sample ∈ E i)
  change ζ * T ≤ (S.card : ℝ) at hSample
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hCard
  · change sample ∈ (if ζ * T ≤ (S.card : ℝ) then {sample | ∀ i ∈ S, sample ∈ E i} else ∅)
    rw [if_pos hSample]
    intro i hi
    exact (mem_filter.mp hi).2

end KacSecondMomentLimitSet
