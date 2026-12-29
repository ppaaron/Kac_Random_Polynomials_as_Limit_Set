import KacFiniteMomentLimitSet.FilteredHighCircleEnvelope
import KacFiniteMomentLimitSet.FilteredKernelCircleBudget
import KacFiniteMomentLimitSet.CenteredCircleExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Metric Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem centered_filtered_high_circle_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 < B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (E F D : Finset ℕ) {t R ℓ θ : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    {h q : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ))) :
    Integrable (fun ω => Real.exp (filteredHighCircleEnvelope X E F D t h q ω /
      (4 * shortKernelCircleScale B θ h))) P ∧
    (∫ ω, Real.exp (filteredHighCircleEnvelope X E F D t h q ω /
      (4 * shortKernelCircleScale B θ h)) ∂P) ≤ 4 * Real.exp (Real.exp 1) := by
  have hCircle (z : ℂ) (hz : z ∈ sphere ((t + t / 2048 : ℝ) : ℂ) |t / 8|) :=
    filtered_high_kernel_circle_budget E F D ht htSmall hR hℓ hStep hB hq hqh hS hSlope hScale
      z (short_high_circle_re_lower ht hz)
  have hCont (i : D) : ContinuousOn (filteredHighDerivativeKernel E F t h q i)
      (sphere ((t + t / 2048 : ℝ) : ℂ) |t / 8|) :=
    (filteredHighDerivativeKernel_analytic E F t h q i).continuousOn.mono (Set.subset_univ _)
  have hVar (z : ℂ) (hz : z ∈ sphere ((t + t / 2048 : ℝ) : ℂ) |t / 8|) :
      (∑ i : D, 2 * ‖filteredHighDerivativeKernel E F t h q i z‖ ^ 2) ≤ (shortKernelCircleScale B θ h) ^ 2 := by
    rw [Finset.sum_coe_sort D (fun i : ℕ => 2 * ‖filteredHighDerivativeKernel E F t h q i z‖ ^ 2)]
    exact (hCircle z hz).2
  exact centered_coefficient_circle_exponential (fun i : D => X i) (fun i => hX i)
    (hInd.precomp Subtype.val_injective) (fun i : D => B * Real.sqrt ((i : ℝ) + 1))
    (fun _ : D => 2) (fun i : D => filteredHighDerivativeKernel E F t h q i)
    (fun _ => by positivity) (fun _ => by norm_num) (fun i => hBound i) (fun i => hMean i) (fun i => hSecond i)
    ((t + t / 2048 : ℝ) : ℂ) (shortKernelCircleScale_pos hB h)
    (fun i => filteredHighDerivativeKernel_measurable E F t h q i) hCont
    (fun z hz i => (hCircle z hz).1 i) hVar

end KacFiniteMomentLimitSet
