import KacSecondMomentLimitSet.FiniteLagBandField
import KacLimitSet2611.ExponentialCoefficientLaw

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

def lagBandVector (m N : ℕ) (ξ : ℕ → ℝ) : Fin (N+1) → ℝ := fun j => ξ (m+j.val)

noncomputable def finiteLagBandComplexField {N : ℕ} (v : Fin (N+1) → ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹*∑ j : Fin (N+1), (v j : ℂ)*Complex.tanh z^(m+j.val)

theorem finite_lag_band_field_projection (ξ : ℕ → ℝ) (m N : ℕ) (z : ℂ) :
    finiteLagBandComplexField (lagBandVector m N ξ) m z = lagBandComplexField ξ m N z := by
  rw [lag_band_complex_field_sum]
  exact congrArg (fun x : ℂ => (Complex.cosh z)⁻¹*x)
    (Fin.sum_univ_eq_sum_range (fun j => (ξ (m+j) : ℂ)*Complex.tanh z^(m+j)) (N+1))

theorem finite_lag_band_signed_field_projection (ξ : ℕ → ℝ) (σ : ℝ) (m N : ℕ) (z : ℂ) :
    finiteLagBandComplexField (fun j => σ^(m+j.val)*lagBandVector m N ξ j) m z =
      lagBandComplexField (signedKacCoefficients σ ξ) m N z :=
  finite_lag_band_field_projection (signedKacCoefficients σ ξ) m N z

theorem continuous_lagBandVector (m N : ℕ) : Continuous (lagBandVector m N) :=
  continuous_pi (fun j => continuous_apply (m+j.val))

noncomputable def lagBandVectorMeasure (ν : Measure ℝ) (m N : ℕ) : Measure (Fin (N+1) → ℝ) :=
  (iidCoefficientMeasure ν).map (lagBandVector m N)

instance lagBandVectorMeasure_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (m N : ℕ) :
    IsProbabilityMeasure (lagBandVectorMeasure ν m N) :=
  Measure.isProbabilityMeasure_map (continuous_lagBandVector m N).measurable.aemeasurable

theorem lag_band_vector_coupling_marginal {ν : Measure ℝ} {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))}
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν) (m N : ℕ) :
    Q.map (fun ω => lagBandVector m N ω.1) = lagBandVectorMeasure ν m N := by
  rw [show (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => lagBandVector m N ω.1) = lagBandVector m N ∘ Prod.fst from rfl,
    ←Measure.map_map (continuous_lagBandVector m N).measurable measurable_fst,hFirst]
  rfl

end KacSecondMomentLimitSet
