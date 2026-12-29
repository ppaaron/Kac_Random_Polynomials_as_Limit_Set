import KacFiniteMomentLimitSet.CappedCoefficientMoments
import KacFiniteMomentLimitSet.OutlierBudget

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem finite_arithmetic_tail_count_le {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (N : ℕ) :
    (∑ i ∈ range N, if a * ((i : ℝ) + 1) < y then (1 : ℝ) else 0) ≤ y / a := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun i : ℕ => a * ((i : ℝ) + 1) < y)
  have hSum : (∑ i ∈ range N, if a * ((i : ℝ) + 1) < y then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hSum]
  by_cases hS : S.Nonempty
  · let j := S.max' hS
    have hj : j ∈ S := S.max'_mem hS
    have hCard : S.card ≤ j + 1 := by
      calc
        _ ≤ (Finset.range (j + 1)).card := card_le_card (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi)))
        _ = _ := card_range _
    have hCardReal : (S.card : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hCard
    have hjTail := (mem_filter.mp hj).2
    exact hCardReal.trans ((le_div_iff₀ ha).mpr (by linarith only [hjTail]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg hy ha.le

theorem outlierThreshold_eq_sqrt (L : ℝ) (i : ℕ) :
    outlierThreshold L i = L * Real.sqrt ((i : ℝ) + 1) := by
  rw [outlierThreshold, Real.sqrt_eq_rpow]

theorem outlier_threshold_event_iff_square {L : ℝ} (hL : 0 < L) (i : ℕ) (x : ℝ) :
    outlierThreshold L i < |x| ↔ L ^ 2 * ((i : ℝ) + 1) < x ^ 2 := by
  rw [outlierThreshold_eq_sqrt]
  have hSq : (L * Real.sqrt ((i : ℝ) + 1)) ^ 2 = L ^ 2 * ((i : ℝ) + 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h := sq_lt_sq₀ (mul_nonneg hL.le (Real.sqrt_nonneg ((i : ℝ) + 1))) (abs_nonneg x)
  simpa only [hSq, sq_abs] using h.symm

theorem finite_outlier_tail_probability_sum_le_second
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ} (hL : 0 < L)
    (hSq : Integrable (fun x : ℝ => x ^ 2) ν) (N : ℕ) :
    (∑ i ∈ range N, ν.real {x : ℝ | outlierThreshold L i < |x|}) ≤
      (∫ x : ℝ, x ^ 2 ∂ν) / L ^ 2 := by
  classical
  let E (i : ℕ) : Set ℝ := {x | outlierThreshold L i < |x|}
  have hE (i : ℕ) : MeasurableSet (E i) := measurableSet_lt measurable_const measurable_id.abs
  have hEach (i : ℕ) : Integrable ((E i).indicator (fun _ => (1 : ℝ))) ν := (integrable_const 1).indicator (hE i)
  have hInt : (∫ x : ℝ, ∑ i ∈ range N, (E i).indicator (fun _ => (1 : ℝ)) x ∂ν) =
      ∑ i ∈ range N, ν.real (E i) := by
    rw [integral_finset_sum _ (fun i _ => hEach i)]
    apply sum_congr rfl
    intro i _
    simp only [integral_indicator_const (1 : ℝ) (hE i), smul_eq_mul, mul_one]
  rw [← hInt, ← integral_div]
  apply integral_mono (integrable_finset_sum _ (fun i _ => hEach i)) (hSq.div_const _)
  intro x
  dsimp only
  have hPoint : (∑ i ∈ range N, (E i).indicator (fun _ => (1 : ℝ)) x) =
      ∑ i ∈ range N, if L ^ 2 * ((i : ℝ) + 1) < x ^ 2 then (1 : ℝ) else 0 := by
    apply sum_congr rfl
    intro i _
    simp only [indicator_apply, E, mem_setOf_eq, outlier_threshold_event_iff_square hL]
  rw [hPoint]
  exact finite_arithmetic_tail_count_le (sq_pos_of_pos hL) (sq_nonneg x) N

theorem finite_capped_mean_square_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ} (hL : 0 < L)
    (hId : Integrable (fun x : ℝ => x) ν) (hSq : Integrable (fun x : ℝ => x ^ 2) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hMass : ∀ i : ℕ, 1 / 2 ≤ ν.real (truncationSet (outlierThreshold L i))) (N : ℕ) :
    (∑ i ∈ range N, truncationMean ν (outlierThreshold L i) ^ 2) ≤ 4 / L ^ 2 := by
  calc
    _ ≤ ∑ i ∈ range N, 4 * ν.real {x : ℝ | outlierThreshold L i < |x|} :=
      sum_le_sum (fun i _ => capped_mean_square_le_four_tail hId hSq hMean hSecond.le (hMass i))
    _ = 4 * ∑ i ∈ range N, ν.real {x : ℝ | outlierThreshold L i < |x|} := (mul_sum _ _ _).symm
    _ ≤ 4 * ((∫ x : ℝ, x ^ 2 ∂ν) / L ^ 2) :=
      mul_le_mul_of_nonneg_left (finite_outlier_tail_probability_sum_le_second hL hSq N) (by norm_num)
    _ = _ := by rw [hSecond]; ring

end KacFiniteMomentLimitSet
