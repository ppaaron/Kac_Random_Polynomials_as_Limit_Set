import Mathlib

set_option autoImplicit false

open MeasureTheory Finset Set
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem finite_subset_exponential_union_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    (F : Finset ι) (E : Finset ι → Set Ω) {A C D δ T : ℝ}
    (hC : 0 ≤ C) (hCard : (F.card : ℝ) ≤ A * T)
    (hEach : ∀ S ⊆ F, (S.card : ℝ) ≤ δ * T →
      P.real (E S) ≤ C * Real.exp (-((D + A * Real.log 2) * T))) :
    P.real {ω | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧ ω ∈ E S} ≤
      C * Real.exp (-(D * T)) := by
  classical
  let Q (S : F.powerset) : Set Ω := if (S.val.card : ℝ) ≤ δ * T then E S.val else ∅
  have hEach' (S : F.powerset) : P.real (Q S) ≤ C * Real.exp (-((D + A * Real.log 2) * T)) := by
    by_cases hS : (S.val.card : ℝ) ≤ δ * T
    · simpa only [Q, if_pos hS] using hEach S.val (mem_powerset.mp S.property) hS
    · simp only [Q, if_neg hS, measureReal_empty]
      positivity
  have hSub : {ω | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧ ω ∈ E S} ⊆ ⋃ S, Q S := by
    rintro ω ⟨S, hSF, hSmall, hω⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨S, mem_powerset.mpr hSF⟩, ?_⟩
    simpa only [Q, if_pos hSmall] using hω
  have hPow : ((2 : ℕ) ^ F.card : ℝ) ≤ Real.exp ((A * Real.log 2) * T) := by
    have hEq : ((2 : ℕ) ^ F.card : ℝ) = Real.exp ((F.card : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hEq]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hCard (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    nlinarith only [hh]
  calc
    _ ≤ ∑ S : F.powerset, P.real (Q S) := (measureReal_mono hSub).trans (measureReal_iUnion_fintype_le Q)
    _ ≤ ∑ _S : F.powerset, C * Real.exp (-((D + A * Real.log 2) * T)) := sum_le_sum (fun S _ => hEach' S)
    _ = ((2 : ℕ) ^ F.card : ℝ) * (C * Real.exp (-((D + A * Real.log 2) * T))) := by simp
    _ ≤ Real.exp ((A * Real.log 2) * T) * (C * Real.exp (-((D + A * Real.log 2) * T))) :=
      mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = C * Real.exp (-(D * T)) := by
      calc
        _ = C * (Real.exp ((A * Real.log 2) * T) * Real.exp (-((D + A * Real.log 2) * T))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring

end KacSecondMomentLimitSet
