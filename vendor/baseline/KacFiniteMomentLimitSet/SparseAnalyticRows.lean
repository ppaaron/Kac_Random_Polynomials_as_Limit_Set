import KacFiniteMomentLimitSet.TruncatedRowDecomposition
import KacFiniteMomentLimitSet.RevealedSparseData

set_option autoImplicit false

open MeasureTheory Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def fullReversedComplexSection (X : ℕ → ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) : ℂ :=
  complexNormalizedSection (fun j => σ ^ j * X (n - j)) n z

noncomputable def largeReversedComplexSection (X : ℕ → ℝ) (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹ * ∑ j ∈ retainedSupport m p n X, ((σ ^ j * X (n - j) : ℝ) : ℂ) * Complex.tanh z ^ j

theorem fullReversedComplexSection_split (X : ℕ → ℝ) (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) :
    fullReversedComplexSection X n σ z = smallReversedComplexSection X m p n σ z +
      largeReversedComplexSection X m p n σ z := by
  classical
  unfold fullReversedComplexSection smallReversedComplexSection complexNormalizedSection largeReversedComplexSection retainedSupport
  rw [← mul_add, sum_filter, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : sparseCutoff m p j < |X (n - j)|
  · simp only [if_pos h, Set.indicator_of_notMem (show X (n - j) ∉ truncationSet (sparseCutoff m p j) from not_le.mpr h),
      mul_zero, Complex.ofReal_zero, zero_mul, zero_add]
  · simp only [if_neg h, Set.indicator_of_mem (show X (n - j) ∈ truncationSet (sparseCutoff m p j) from le_of_not_gt h),
      id_eq, add_zero]

theorem largeReversedComplexSection_revealed {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    (X : ℕ → ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) :
    largeReversedComplexSection (fun i => revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X i)) m p n σ z =
      largeReversedComplexSection X m p n σ z := by
  classical
  unfold largeReversedComplexSection
  rw [retainedSupport_revealed hm hp]
  congr 1
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [retained_value_is_revealed hm hp hj]

theorem complexNormalizedSection_analytic (a : ℕ → ℝ) (n : ℕ)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    AnalyticAt ℂ (complexNormalizedSection a n) z := by
  have hEq : complexNormalizedSection a n = fun w : ℂ =>
      ∑ j ∈ range (n + 1), (a j : ℂ) * ((Complex.cosh w)⁻¹ * Complex.tanh w ^ j) := by
    funext w
    unfold complexNormalizedSection
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hEq]
  exact Finset.analyticAt_fun_sum (f := fun j w => (a j : ℂ) * ((Complex.cosh w)⁻¹ * Complex.tanh w ^ j)) (range (n + 1))
    (fun j _ => analyticAt_const.mul (complex_kac_kernel_analytic hx hy j))

theorem largeReversedComplexSection_analytic (X : ℕ → ℝ) (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    AnalyticAt ℂ (largeReversedComplexSection X m p n σ) z := by
  have hEq : largeReversedComplexSection X m p n σ = fun w : ℂ =>
      ∑ j ∈ retainedSupport m p n X, ((σ ^ j * X (n - j) : ℝ) : ℂ) * ((Complex.cosh w)⁻¹ * Complex.tanh w ^ j) := by
    funext w
    unfold largeReversedComplexSection
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hEq]
  exact Finset.analyticAt_fun_sum
    (f := fun j w => ((σ ^ j * X (n - j) : ℝ) : ℂ) * ((Complex.cosh w)⁻¹ * Complex.tanh w ^ j)) (retainedSupport m p n X)
    (fun j _ => analyticAt_const.mul (complex_kac_kernel_analytic hx hy j))

theorem fullReversedComplexSection_representation (X : ℕ → ℝ) (G : ℤ → ℝ)
    (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) :
    fullReversedComplexSection X n σ z = complexGaussianDegreeRaw n G σ z +
      largeReversedComplexSection X m p n σ z +
      (smallReversedComplexSection X m p n σ z - complexGaussianDegreeRaw n G σ z) := by
  rw [fullReversedComplexSection_split]
  ring

end KacFiniteMomentLimitSet
