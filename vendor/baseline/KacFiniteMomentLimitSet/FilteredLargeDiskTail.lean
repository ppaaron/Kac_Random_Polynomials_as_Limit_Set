import KacFiniteMomentLimitSet.FilteredEnvelopeExponential
import KacFiniteMomentLimitSet.ExponentialEnvelopeTail

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Filter Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem filteredGaussian_complex_disk_family_large_tail (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ∀ β G : ℝ, 0 < β → 0 < G → ∀ D : ℝ,
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ P : Fin N → ℝ[X], (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u : Fin N → ℝ, (∀ i, 2 ≤ u i) →
      gaussianCoefficientMeasure.real {sample | ∃ i : Fin N, ∃ z : ℂ,
        ‖z - (u i : ℂ)‖ ≤ ρ / 2 ∧ Real.exp (T ^ β) < ‖filteredGaussianComplexProcess (P i) sample z‖} ≤
        Real.exp (-D * T) := by
  obtain ⟨ρ, M, hρ, hρ₁, hM, hEnvelope⟩ := filteredGaussianComplexProcess_exponential_envelope k
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  intro β G hβ hG D
  filter_upwards [eventually_exponential_envelope_family_tail (μ := gaussianCoefficientMeasure) hβ hG hM D]
    with T hTail
  intro N hN P hP hDegree u hu
  let f (i : Fin N) (sample : ℕ → ℝ) : ℝ := filteredComplexCircleEnvelope (P i) (u i) ρ sample
  have hMoment (i : Fin N) :
      Integrable (fun sample => Real.exp (f i sample / 4)) gaussianCoefficientMeasure ∧
        (∫ sample, Real.exp (f i sample / 4) ∂gaussianCoefficientMeasure) ≤ M :=
    (hEnvelope (P i) (hP i) (hDegree i) (u i) (hu i)).2
  have hTail' := hTail N hN f hMoment
  have hGood : ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ i : Fin N, ∀ z : ℂ,
      ‖z - (u i : ℂ)‖ ≤ ρ / 2 → ‖filteredGaussianComplexProcess (P i) sample z‖ ≤ f i sample :=
    ae_all_iff.mpr (fun i => (hEnvelope (P i) (hP i) (hDegree i) (u i) (hu i)).1)
  have hSub : {sample | ∃ i : Fin N, ∃ z : ℂ,
      ‖z - (u i : ℂ)‖ ≤ ρ / 2 ∧ Real.exp (T ^ β) < ‖filteredGaussianComplexProcess (P i) sample z‖}
      ≤ᵐ[gaussianCoefficientMeasure] {sample | ∃ i : Fin N, Real.exp (T ^ β) < f i sample} := by
    filter_upwards [hGood] with sample hsample
    rintro ⟨i, z, hz, hNorm⟩
    exact ⟨i, hNorm.trans_le (hsample i z hz)⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)).trans hTail'

end KacFiniteMomentLimitSet
