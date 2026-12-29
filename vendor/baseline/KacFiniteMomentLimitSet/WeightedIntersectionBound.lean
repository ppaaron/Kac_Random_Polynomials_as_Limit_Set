import Mathlib

set_option autoImplicit false

open MeasureTheory Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exists_weighted_ratio_ge_sum {ι : Type*} (S : Finset ι) (p x : ι → ℝ)
    (hS : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i)
    (hMass : (∑ i ∈ S, p i) ≤ 1) (hx : 0 ≤ ∑ i ∈ S, x i) :
    ∃ i ∈ S, (∑ j ∈ S, x j) ≤ x i / p i := by
  by_contra! h
  have hTerm (i : ι) (hi : i ∈ S) : x i < (∑ j ∈ S, x j) * p i :=
    (div_lt_iff₀ (hp i hi)).mp (h i hi)
  have hStrict : (∑ i ∈ S, x i) < ∑ i ∈ S, (∑ j ∈ S, x j) * p i := by
    obtain ⟨i, hi⟩ := hS
    exact Finset.sum_lt_sum (fun j hj => (hTerm j hj).le) ⟨i, hi, hTerm i hi⟩
  have hUpper : (∑ i ∈ S, (∑ j ∈ S, x j) * p i) ≤ ∑ i ∈ S, x i := by
    rw [← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass hx
  exact (not_lt_of_ge hUpper) hStrict

theorem measureReal_intersection_le_exp_of_weighted_bounds
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : Finset ι) (E : ι → Set Ω) (p x : ι → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ i ∈ S, 0 < p i) (hMass : (∑ i ∈ S, p i) ≤ 1)
    (hx : 0 ≤ ∑ i ∈ S, x i)
    (hBound : ∀ i ∈ S, μ.real (E i) ≤ Real.exp (-(A * (x i / p i)))) :
    μ.real (⋂ i ∈ S, E i) ≤ Real.exp (-(A * ∑ i ∈ S, x i)) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi, hRatio⟩ := exists_weighted_ratio_ge_sum S p x hS hp hMass hx
    have hSub : (⋂ j ∈ S, E j) ⊆ E i := by
      intro ω hω
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hω i) hi
    exact (measureReal_mono hSub).trans ((hBound i hi).trans
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hRatio hA))))
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [hEmpty, Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.sum_empty,
      mul_zero, neg_zero, Real.exp_zero, probReal_univ, le_refl]

end KacFiniteMomentLimitSet
