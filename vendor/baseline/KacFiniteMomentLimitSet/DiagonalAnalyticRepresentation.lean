import KacFiniteMomentLimitSet.BlockAnalyticComparison
import KacFiniteMomentLimitSet.DyadicAnalyticScales
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.CommonPathCouplings
import KacFiniteMomentLimitSet.SparseAnalyticRows

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem ae_analytic_representation_after_diagonal
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Λ} [IsProbabilityMeasure R]
    (W : ℕ → Ω → Λ) (hW : ∀ b, MeasurePreserving (W b) P R)
    (X : Λ → ℕ → ℝ) (G : ℕ → Λ → ℤ → ℝ) (q : ℕ → ℝ) (p κ D : ℝ)
    (hTail : ∀ᶠ b : ℕ in atTop,
      R.real (blockAnalyticComparisonBadEvent p κ D (dyadicLogScale b) (q b) X (G b)) ≤
        Real.exp (-2 * dyadicLogScale b)) :
    ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop,
      ∀ σ : ℝ, |σ| = 1 → ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ z : ℂ,
      z.re ∈ Icc (Real.log (dyadicSparseScale q b : ℝ) / 2) (gaussianCoreRight (dyadicLogScale b)) →
      |z.im| ≤ 1 / 4 →
      ‖smallReversedComplexSection (X (W b ω)) (dyadicSparseScale q b) p n σ z -
        complexGaussianDegreeRaw n (G b (W b ω)) σ z‖ ≤ Real.exp (-D * dyadicLogScale b ^ κ) := by
  let Q (b : ℕ) (ω : Ω) :=
    ∀ σ : ℝ, |σ| = 1 → ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ z : ℂ,
    z.re ∈ Icc (Real.log (dyadicSparseScale q b : ℝ) / 2) (gaussianCoreRight (dyadicLogScale b)) →
    |z.im| ≤ 1 / 4 →
    ‖smallReversedComplexSection (X (W b ω)) (dyadicSparseScale q b) p n σ z -
      complexGaussianDegreeRaw n (G b (W b ω)) σ z‖ ≤ Real.exp (-D * dyadicLogScale b ^ κ)
  apply ae_eventually_of_eventually_summable_exceptions Q _
    (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hTail] with b hb
  let E := blockAnalyticComparisonBadEvent p κ D (dyadicLogScale b) (q b) X (G b)
  refine ⟨W b ⁻¹' E, (measureReal_preimage_le_of_preserving (hW b) E).trans hb, ?_⟩
  intro ω hω σ hσ n hn z hz hy
  apply le_of_not_gt
  intro hBad
  apply hω
  have hnLower : Real.exp (dyadicLogScale b) ≤ (n : ℝ) := by
    rw [dyadicLogScale_exp]
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hnUpper : n + 1 ≤ analyticBlockSize (dyadicLogScale b) := by
    rw [analyticBlockSize_dyadic]
    have h := (Finset.mem_Ico.mp hn).2
    omega
  exact ⟨σ, hσ, n, hnLower, hnUpper, z, hz, hy, hBad⟩

theorem fullReversedComplexSection_eq_small_of_no_retained
    (X : ℕ → ℝ) (m : ℕ) (p : ℝ) (n : ℕ)
    (hNo : ¬(retainedSupport m p n X).Nonempty) (σ : ℝ) (z : ℂ) :
    fullReversedComplexSection X n σ z = smallReversedComplexSection X m p n σ z := by
  have hEmpty : retainedSupport m p n X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNo
  rw [fullReversedComplexSection_split X m p n σ z]
  simp only [largeReversedComplexSection, hEmpty, Finset.sum_empty, mul_zero, add_zero]

end KacFiniteMomentLimitSet
