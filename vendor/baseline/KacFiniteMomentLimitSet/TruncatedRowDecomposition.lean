import KacFiniteMomentLimitSet.AnalyticResidualRow
import KacFiniteMomentLimitSet.TruncationBiasBound
import KacFiniteMomentLimitSet.BilateralComplexTail
import KacFiniteMomentLimitSet.TruncationVariance

set_option autoImplicit false

open MeasureTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem complexNormalizedSection_add (a b : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    complexNormalizedSection (fun j => a j + b j) n z =
      complexNormalizedSection a n z + complexNormalizedSection b n z := by
  simp only [complexNormalizedSection, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem complexNormalizedSection_sub (a b : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    complexNormalizedSection (fun j => a j - b j) n z =
      complexNormalizedSection a n z - complexNormalizedSection b n z := by
  simp only [complexNormalizedSection, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem complexNormalizedSection_const_mul (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    complexNormalizedSection (fun j => c * a j) n z = (c : ℂ) * complexNormalizedSection a n z := by
  simp only [complexNormalizedSection, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

noncomputable def smallReversedComplexSection (X : ℕ → ℝ) (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) : ℂ :=
  complexNormalizedSection (fun j => σ ^ j * (truncationSet (sparseCutoff m p j)).indicator id (X (n - j))) n z

theorem smallReversedComplexSection_decomposition {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B : ℝ} (hMass : ν (truncationSet B) ≠ 0) (hp : 1 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (hMean : (∫ x : ℝ, x ∂ν) = 0)
    (X η : ℕ → ℝ) (G : ℤ → ℝ) (m n : ℕ) (σ : ℝ) (z : ℂ) :
    smallReversedComplexSection X m p n σ z - complexGaussianDegreeRaw n G σ z =
      complexNormalizedSection (fun j => σ ^ j * (η (n - j) - truncationMean ν B -
        Real.sqrt (truncationVariance ν B) * gaussianForwardCoefficients G (n - j))) n z +
      complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (fun i => (X i, η i)) j) n z -
      complexNormalizedSection (fun j => σ ^ j * sparseTailMean ν m p j) n z +
      ((Real.sqrt (truncationVariance ν B) - 1 : ℝ) : ℂ) *
        complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z +
      (complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z -
        complexGaussianDegreeRaw n G σ z) := by
  have hMeanFormula (j : ℕ) : (∫ v, filledResidual (sparseCutoff m p j) v ∂filledPairLaw ν B) =
      -sparseTailMean ν m p j - truncationMean ν B := filledResidual_mean_formula hMass hp hM hMean
  have hRow : (fun j => σ ^ j * (truncationSet (sparseCutoff m p j)).indicator id (X (n - j))) =
      (fun j => ((σ ^ j * (η (n - j) - truncationMean ν B -
        Real.sqrt (truncationVariance ν B) * gaussianForwardCoefficients G (n - j)) +
        σ ^ j * centeredResidualRow ν B m p n (fun i => (X i, η i)) j) -
        σ ^ j * sparseTailMean ν m p j) +
        ((Real.sqrt (truncationVariance ν B) - 1) * (σ ^ j * gaussianForwardCoefficients G (n - j))) +
        σ ^ j * gaussianForwardCoefficients G (n - j)) := by
    funext j
    unfold centeredResidualRow
    rw [hMeanFormula]
    dsimp only [filledResidual, id_eq]
    change σ ^ j * (truncationSet (sparseCutoff m p j)).indicator (fun x : ℝ => x) (X (n - j)) = _
    ring
  unfold smallReversedComplexSection
  rw [hRow]
  simp only [complexNormalizedSection_add, complexNormalizedSection_sub, complexNormalizedSection_const_mul]
  ring

theorem smallReversedComplexSection_error_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B : ℝ} (hMass : ν (truncationSet B) ≠ 0) (hp : 1 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (hMean : (∫ x : ℝ, x ∂ν) = 0)
    (X η : ℕ → ℝ) (G : ℤ → ℝ) (m n : ℕ) (σ : ℝ) (z : ℂ) :
    ‖smallReversedComplexSection X m p n σ z - complexGaussianDegreeRaw n G σ z‖ ≤
      ‖complexNormalizedSection (fun j => σ ^ j * (η (n - j) - truncationMean ν B -
        Real.sqrt (truncationVariance ν B) * gaussianForwardCoefficients G (n - j))) n z‖ +
      ‖complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (fun i => (X i, η i)) j) n z‖ +
      ‖complexNormalizedSection (fun j => σ ^ j * sparseTailMean ν m p j) n z‖ +
      ‖((Real.sqrt (truncationVariance ν B) - 1 : ℝ) : ℂ) *
        complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z‖ +
      ‖complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z -
        complexGaussianDegreeRaw n G σ z‖ := by
  rw [smallReversedComplexSection_decomposition hMass hp hM hMean]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)

end KacFiniteMomentLimitSet
