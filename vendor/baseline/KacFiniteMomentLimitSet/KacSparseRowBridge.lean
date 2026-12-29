import KacFiniteMomentLimitSet.CommonSparseRepresentation
import KacFiniteMomentLimitSet.GaussianComplexEuler
import KacLimitSet2611.GaussianForwardSignedLaw
import KacLimitSet2611.KacSechIntervalCount
import KacFiniteMomentLimitSet.SelectedFineCells
import KacFiniteMomentLimitSet.SparseComplexInterpolation

set_option autoImplicit false

open MeasureTheory Set Finset Polynomial KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def gaussianSignedBackwardCoefficients (n : ℕ) (σ : ℝ) (G : ℤ → ℝ) : ℕ → ℝ :=
  signedKacCoefficients σ (gaussianBackwardCoefficients n G)

theorem gaussianSignedBackwardCoefficients_preserving (n : ℕ) {σ : ℝ} (hσ : |σ| = 1) :
    MeasurePreserving (gaussianSignedBackwardCoefficients n σ) gaussianBilateralMeasure gaussianCoefficientMeasure := by
  have hBackward : MeasurePreserving (gaussianBackwardCoefficients (n : ℤ)) gaussianBilateralMeasure gaussianCoefficientMeasure :=
    ⟨measurable_gaussianBackwardCoefficients _, gaussianBackwardCoefficients_map _⟩
  exact (signedKacCoefficients_measurePreserving hσ).comp hBackward

theorem gaussianSignedBackwardCoefficients_complex_series (n : ℕ) (σ : ℝ) (G : ℤ → ℝ) (z : ℂ) :
    gaussianComplexSechSeries (gaussianSignedBackwardCoefficients n σ G) z = complexGaussianDegreeRaw n G σ z := by
  simp only [gaussianComplexSechSeries, filteredGaussianRaw, filteredComplexPowerSeries,
    eval_one, one_mul, complexGaussianDegreeRaw, gaussianComplexPowerSeries]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply tsum_congr
  intro j
  simp only [gaussianSignedBackwardCoefficients, signedKacCoefficients, Complex.ofReal_mul,
    Complex.ofReal_pow, mul_pow]
  ring

noncomputable def retainedExponents (m : ℕ) (p : ℝ) (n : ℕ) (X : ℕ → ℝ) :
    Fin (retainedSupport m p n X).card → ℕ := (retainedSupport m p n X).orderEmbOfFin rfl

noncomputable def retainedSignedAmplitudes (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (X : ℕ → ℝ)
    (i : Fin (retainedSupport m p n X).card) : ℝ :=
  σ ^ retainedExponents m p n X i * X (n - retainedExponents m p n X i)

theorem largeReversedComplexSection_eq_sparse_profile (X : ℕ → ℝ) (m : ℕ) (p : ℝ)
    (n : ℕ) (σ : ℝ) (z : ℂ) :
    largeReversedComplexSection X m p n σ z =
      sparseComplexTanhProfile (retainedSignedAmplitudes m p n σ X) (retainedExponents m p n X) z := by
  unfold largeReversedComplexSection sparseComplexTanhProfile
  congr 1
  exact (sum_ordered_finset (retainedSupport m p n X)
    (fun j => ((σ ^ j * X (n - j) : ℝ) : ℂ) * Complex.tanh z ^ j)).symm

theorem complexNormalizedSection_ofReal (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    complexNormalizedSection a n (u : ℂ) = (kacSechEval a n u : ℂ) := by
  simp only [complexNormalizedSection, kacSechEval, kacEval, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_cosh, Complex.ofReal_tanh]

theorem fullReversedComplexSection_ofReal (X : ℕ → ℝ) (n : ℕ) (σ u : ℝ) :
    fullReversedComplexSection X n σ (u : ℂ) =
      (kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n X)) n u : ℂ) := by
  rw [fullReversedComplexSection, complexNormalizedSection_ofReal]
  rfl

theorem fullReversedComplexSection_real (X : ℕ → ℝ) (n : ℕ) (σ u : ℝ) :
    (fullReversedComplexSection X n σ (u : ℂ)).im = 0 := by
  rw [fullReversedComplexSection_ofReal]
  exact Complex.ofReal_im _

theorem fullReversedComplexSection_analytic_real (X : ℕ → ℝ) (n : ℕ) (σ u : ℝ) :
    AnalyticAt ℂ (fullReversedComplexSection X n σ) (u : ℂ) := by
  have hc : Complex.cosh (u : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  have hTanh : AnalyticAt ℂ Complex.tanh (u : ℂ) := Complex.analyticAt_sinh.div Complex.analyticAt_cosh hc
  exact (Complex.analyticAt_cosh.inv hc).mul ((range (n + 1)).analyticAt_fun_sum
    (fun j _ => analyticAt_const.mul (hTanh.pow j)))

theorem analyticRowRemainder_real (X : ℕ → ℝ) (G : ℤ → ℝ) (m : ℕ) (p : ℝ) (n : ℕ) (σ u : ℝ) :
    (analyticRowRemainder X G m p n σ (u : ℂ)).im = 0 := by
  rw [analyticRowRemainder, smallReversedComplexSection, complexNormalizedSection_ofReal,
    complexGaussianDegreeRaw_ofReal]
  simp only [Complex.sub_im, Complex.ofReal_im, sub_self]

theorem fullReversedComplexSection_standard_sparse_representation (X : ℕ → ℝ) (G : ℤ → ℝ)
    (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) :
    fullReversedComplexSection X n σ z =
      gaussianComplexSechSeries (gaussianSignedBackwardCoefficients n σ G) z +
        sparseComplexTanhProfile (retainedSignedAmplitudes m p n σ X) (retainedExponents m p n X) z +
          analyticRowRemainder X G m p n σ z := by
  rw [gaussianSignedBackwardCoefficients_complex_series, ← largeReversedComplexSection_eq_sparse_profile]
  exact fullReversedComplexSection_sparse_representation X G m p n σ z

theorem fullReversedComplexSection_root_count {X : ℕ → ℝ} {n : ℕ} {σ : ℝ}
    (hP : kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n X)) n ≠ 0) (a b : ℝ) :
    {u | u ∈ Icc a b ∧ (fullReversedComplexSection X n σ (u : ℂ)).re = 0}.ncard =
      realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n X)) n)
        (Icc (Real.tanh a) (Real.tanh b)) := by
  simp only [fullReversedComplexSection_ofReal, Complex.ofReal_re]
  exact ncard_kacSechEval_interval_eq_realRootCount hP a b

end KacFiniteMomentLimitSet
