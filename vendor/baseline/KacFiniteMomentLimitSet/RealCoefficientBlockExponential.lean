import KacFiniteMomentLimitSet.DyadicKernelSquareBudget
import KacFiniteMomentLimitSet.WeightedCenteredExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem independent_real_coefficient_block_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (D : Finset ℕ) {k : ℕ} (hD : D ⊆ physicalDyadicBlock k)
    (c : ℕ → ℝ) {U : ℝ} (hU : 0 < U)
    (hKernel : ∀ i ∈ D, Real.sqrt ((i : ℝ) + 1) * |c i| ≤ U) :
    Integrable (fun ω => Real.exp (|∑ i ∈ D, c i * X i ω| / ((B + 2) * U))) P ∧
      (∫ ω, Real.exp (|∑ i ∈ D, c i * X i ω| / ((B + 2) * U)) ∂P) ≤ 2 * Real.exp (Real.exp 1) := by
  have hBudget := dyadic_kernel_radius_variance_budget c D hD hU.le hB
    (by simpa only [Real.norm_eq_abs] using hKernel)
  have hVar : (∑ i : D, 2 * c i ^ 2) ≤ ((B + 2) * U) ^ 2 := by
    rw [Finset.sum_coe_sort D (fun i : ℕ => 2 * c i ^ 2)]
    simpa only [Real.norm_eq_abs, sq_abs] using hBudget.2
  have hRadius (i : D) : |c i| * (B * Real.sqrt ((i : ℝ) + 1)) ≤ (B + 2) * U := by
    simpa only [Real.norm_eq_abs] using hBudget.1 i i.property
  have hExp := independent_weighted_centered_absolute_exponential (fun i : D => X i)
    (fun i => hX i) (hInd.precomp Subtype.val_injective)
    (fun i : D => B * Real.sqrt ((i : ℝ) + 1)) (fun _ : D => 2) (fun i : D => c i)
    (fun i => hBound i) (fun i => hMean i) (fun i => hSecond i) (by positivity) hRadius hVar
  have hSum (ω : Ω) : (∑ i : D, c i * X i ω) = ∑ i ∈ D, c i * X i ω :=
    Finset.sum_coe_sort D (fun i : ℕ => c i * X i ω)
  simpa only [hSum] using hExp

end KacFiniteMomentLimitSet
