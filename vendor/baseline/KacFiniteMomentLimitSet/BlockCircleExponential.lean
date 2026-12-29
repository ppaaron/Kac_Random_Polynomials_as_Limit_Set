import KacFiniteMomentLimitSet.DyadicKernelSquareBudget
import KacFiniteMomentLimitSet.CenteredCircleExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Metric Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem independent_coefficient_block_circle_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (D : Finset ℕ) {ℓ : ℕ} (hD : D ⊆ physicalDyadicBlock ℓ)
    (c : ℕ → ℂ → ℂ) (hMeas : ∀ i, Measurable (c i)) (z₀ : ℂ) (R : ℝ)
    (hCont : ∀ i, ContinuousOn (c i) (sphere z₀ |R|)) {U : ℝ} (hU : 0 < U)
    (hKernel : ∀ z ∈ sphere z₀ |R|, ∀ i ∈ D, Real.sqrt ((i : ℝ) + 1) * ‖c i z‖ ≤ U) :
    Integrable (fun ω => Real.exp (centeredCoefficientCircleEnvelope (fun i : D => X i)
      (fun i : D => c i) z₀ R ω / (4 * ((B + 2) * U)))) P ∧
    (∫ ω, Real.exp (centeredCoefficientCircleEnvelope (fun i : D => X i)
      (fun i : D => c i) z₀ R ω / (4 * ((B + 2) * U))) ∂P) ≤ 4 * Real.exp (Real.exp 1) := by
  have hBudget (z : ℂ) (hz : z ∈ sphere z₀ |R|) :=
    dyadic_kernel_radius_variance_budget (fun i => c i z) D hD hU.le hB (hKernel z hz)
  have hVar (z : ℂ) (hz : z ∈ sphere z₀ |R|) :
      (∑ i : D, 2 * ‖c i z‖ ^ 2) ≤ ((B + 2) * U) ^ 2 := by
    rw [Finset.sum_coe_sort D (fun i : ℕ => 2 * ‖c i z‖ ^ 2)]
    exact (hBudget z hz).2
  exact centered_coefficient_circle_exponential (fun i : D => X i) (fun i => hX i)
    (hInd.precomp Subtype.val_injective) (fun i : D => B * Real.sqrt ((i : ℝ) + 1))
    (fun _ : D => 2) (fun i : D => c i) (fun _ => by positivity) (fun _ => by norm_num)
    (fun i => hBound i) (fun i => hMean i) (fun i => hSecond i) z₀ (by positivity)
    (fun i => hMeas i) (fun i => hCont i) (fun z hz i => (hBudget z hz).1 i i.property) hVar

end KacFiniteMomentLimitSet
