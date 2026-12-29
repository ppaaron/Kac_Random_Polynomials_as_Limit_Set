import KacFiniteMomentLimitSet.BlockCircleExponential
import KacFiniteMomentLimitSet.KernelDyadicLocalization
import KacFiniteMomentLimitSet.FilteredKernelLogLocalization
import KacFiniteMomentLimitSet.FilteredHighCircleEnvelope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Metric Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def dyadicHighKernelScale (h : ℝ) (u k : ℕ) : ℝ :=
  (2 * (h + 1)) * Real.exp (-(h / 16)) *
    Real.exp (-(Real.log 2 / 16) * |(k : ℝ) - (u : ℝ)|)

theorem dyadicHighKernelScale_pos {h : ℝ} (hh : 0 ≤ h) (u k : ℕ) : 0 < dyadicHighKernelScale h u k := by
  unfold dyadicHighKernelScale
  positivity

set_option maxHeartbeats 1400000 in
theorem filtered_high_block_circle_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (E F D : Finset ℕ) {t R ℓ θ : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    {h q : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8) (hθ : θ ≤ 1 / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ)))
    {u k : ℕ} (hLo : 1 ≤ t * (2 : ℝ) ^ u) (hHi : t * (2 : ℝ) ^ u ≤ 2)
    (hD : D ⊆ physicalDyadicBlock k) :
    Integrable (fun ω => Real.exp (filteredHighCircleEnvelope X E F D t h q ω /
      (4 * ((B + 2) * dyadicHighKernelScale (h : ℝ) u k)))) P ∧
    (∫ ω, Real.exp (filteredHighCircleEnvelope X E F D t h q ω /
      (4 * ((B + 2) * dyadicHighKernelScale (h : ℝ) u k))) ∂P) ≤ 4 * Real.exp (Real.exp 1) := by
  have hh : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hKernel (z : ℂ) (hz : z ∈ sphere ((t + t / 2048 : ℝ) : ℂ) |t / 8|) :
      ∀ i ∈ D, Real.sqrt ((i : ℝ) + 1) * ‖filteredHighDerivativeKernel E F t h q i z‖ ≤
        dyadicHighKernelScale (h : ℝ) u k := by
    have hzRe := short_high_circle_re_lower ht hz
    have hLog := filtered_high_kernel_log_localization E F ht htSmall hR hℓ hStep hq hqh hS hSlope hθ hScale
    have hDyadic := kernel_dyadic_radius_from_log_localization (ℓ := k)
      (fun i => filteredHighDerivativeKernel E F t h q i z) ht hh hLo hHi (fun i _ => hLog i z hzRe)
    exact fun i hi => hDyadic i (hD hi)
  exact independent_coefficient_block_circle_exponential X hX hInd hB hBound hMean hSecond D hD
    (fun i => filteredHighDerivativeKernel E F t h q i)
    (fun i => filteredHighDerivativeKernel_measurable E F t h q i) ((t + t / 2048 : ℝ) : ℂ) (t / 8)
    (fun i => (filteredHighDerivativeKernel_analytic E F t h q i).continuousOn.mono (Set.subset_univ _))
    (dyadicHighKernelScale_pos (Nat.cast_nonneg h) u k) hKernel

end KacFiniteMomentLimitSet
