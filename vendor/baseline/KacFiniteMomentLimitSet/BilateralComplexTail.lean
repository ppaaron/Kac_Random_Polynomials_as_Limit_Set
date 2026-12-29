import KacFiniteMomentLimitSet.ComplexSeriesTail
import KacFiniteMomentLimitSet.ComplexKacKernel
import KacFiniteMomentLimitSet.ComplexSectionDerivative
import KacLimitSet2611.GaussianComplexSeries
import KacLimitSet2611.GaussianForwardCoordinates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def gaussianNegativeCoefficients (G : ℤ → ℝ) (j : ℕ) : ℝ := G (Int.negSucc j)

theorem gaussianNegativeCoefficients_preserving :
    MeasurePreserving gaussianNegativeCoefficients gaussianBilateralMeasure gaussianCoefficientMeasure := by
  refine ⟨measurable_reindexCoefficients _, gaussianProductMeasure_map_reindex _ ?_⟩
  intro i j h
  change Int.negSucc i = Int.negSucc j at h
  omega

noncomputable def complexGaussianDegreeRaw (n : ℕ) (G : ℤ → ℝ) (σ : ℝ) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹ * gaussianComplexPowerSeries (gaussianBackwardCoefficients n G) ((σ : ℂ) * Complex.tanh z)

theorem complexGaussianDegreeRaw_tail_bound {G : ℤ → ℝ} {T σ : ℝ}
    (hT : 0 ≤ T) (hσ : |σ| = 1)
    (hNegative : ∀ j : ℕ, |gaussianNegativeCoefficients G j| ≤ T * ((j : ℝ) + 1))
    (n : ℕ) {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖complexGaussianDegreeRaw n G σ z -
      complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z‖ ≤
        2 * T * Real.exp (-z.re) * ‖Complex.tanh z‖ ^ (n + 1) / (1 - ‖Complex.tanh z‖) ^ 2 := by
  let a (j : ℕ) : ℂ := (gaussianBackwardCoefficients n G j : ℂ)
  let w := (σ : ℂ) * Complex.tanh z
  have hW : ‖w‖ = ‖Complex.tanh z‖ := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul]
  have hTail (k : ℕ) : ‖a (k + (n + 1))‖ ≤ T * ((k : ℝ) + 1) := by
    have hIndex : (n : ℤ) - ((k + (n + 1) : ℕ) : ℤ) = Int.negSucc k := by omega
    simpa only [a, gaussianBackwardCoefficients, Complex.norm_real, Real.norm_eq_abs, hIndex,
      gaussianNegativeCoefficients] using hNegative k
  have h := complex_series_tail_bound hT (norm_nonneg (Complex.tanh z))
    (complex_tanh_strip_lt_one hx hy) hW.le hTail
  have hPartial : (Complex.cosh z)⁻¹ * (∑ j ∈ range (n + 1), a j * w ^ j) =
      complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z := by
    unfold complexNormalizedSection
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hIndex : (n : ℤ) - (j : ℤ) = ((n - j : ℕ) : ℤ) := (Int.ofNat_sub hjn).symm
    simp only [a, w, gaussianBackwardCoefficients, gaussianForwardCoefficients,
      hIndex, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hEq : complexGaussianDegreeRaw n G σ z -
      complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z =
      (Complex.cosh z)⁻¹ * ((∑' j, a j * w ^ j) - ∑ j ∈ range (n + 1), a j * w ^ j) := by
    rw [← hPartial]
    change (Complex.cosh z)⁻¹ * (∑' j, a j * w ^ j) -
      (Complex.cosh z)⁻¹ * (∑ j ∈ range (n + 1), a j * w ^ j) = _
    ring
  rw [hEq, norm_mul]
  calc
    _ ≤ ‖(Complex.cosh z)⁻¹‖ * (T * ‖Complex.tanh z‖ ^ (n + 1) / (1 - ‖Complex.tanh z‖) ^ 2) :=
      mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)
    _ ≤ (2 * Real.exp (-z.re)) * (T * ‖Complex.tanh z‖ ^ (n + 1) / (1 - ‖Complex.tanh z‖) ^ 2) :=
      mul_le_mul_of_nonneg_right (complex_sech_strip_bound hx hy) (by positivity)
    _ = _ := by ring

end KacFiniteMomentLimitSet
