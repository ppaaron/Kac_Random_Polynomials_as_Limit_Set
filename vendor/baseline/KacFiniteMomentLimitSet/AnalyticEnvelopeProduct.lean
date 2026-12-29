import KacFiniteMomentLimitSet.FiniteProductMomentBound
import KacFiniteMomentLimitSet.FilteredAnalyticEnvelope

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

theorem one_add_factorial_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ sample, 0 ≤ f sample)
    (hfMeas : AEStronglyMeasurable f μ) {M : ℝ} (n : ℕ)
    (hMoment : Integrable (fun sample => f sample ^ n) μ ∧
      (∫ sample, f sample ^ n ∂μ) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ)) :
    Integrable (fun sample => (1 + f sample) ^ n) μ ∧
      (∫ sample, (1 + f sample) ^ n ∂μ) ≤ (1 + M) * (8 : ℝ) ^ n * (n.factorial : ℝ) := by
  have hEnvelope : Integrable (fun sample => (2 : ℝ) ^ n * (1 + f sample ^ n)) μ :=
    ((integrable_const 1).add hMoment.1).const_mul _
  have hInt : Integrable (fun sample => (1 + f sample) ^ n) μ := by
    apply hEnvelope.mono' ((aestronglyMeasurable_const.add hfMeas).aemeasurable.pow_const n).aestronglyMeasurable
    exact ae_of_all _ (fun sample => by
      dsimp only [Pi.add_apply]
      have hOne : 0 ≤ 1 + f sample := by linarith only [hf sample]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hOne n)]
      exact nonnegative_one_add_power_bound (hf sample) n)
  refine ⟨hInt, ?_⟩
  have h := integral_mono hInt hEnvelope (fun sample => nonnegative_one_add_power_bound (hf sample) n)
  rw [integral_const_mul, integral_add (integrable_const 1) hMoment.1] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hFact : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hFour : 1 ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hBase : 1 ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) := by
    simpa only [one_mul] using mul_le_mul hFour hFact (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hFour)
  calc
    _ ≤ _ := h
    _ ≤ (2 : ℝ) ^ n * (1 + M * (4 : ℝ) ^ n * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hMoment.2) (by positivity)
    _ ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ n * (n.factorial : ℝ) + M * (4 : ℝ) ^ n * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hBase (le_refl _)) (by positivity)
    _ = _ := by
      rw [show (8 : ℝ) ^ n = (2 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
      ring

theorem nonnegative_factorial_family_product_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (f : Fin m → Ω → ℝ) (hf : ∀ i sample, 0 ≤ f i sample) (M : ℝ)
    (hMom : ∀ i, ∀ n : ℕ, Integrable (fun sample => f i sample ^ n) μ ∧
      (∫ sample, f i sample ^ n ∂μ) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ)) :
    Integrable (fun sample => ∏ i : Fin m, (1 + f i sample)) μ ∧
      (∫ sample, ∏ i : Fin m, (1 + f i sample) ∂μ) ≤
        (1 + M) * (8 : ℝ) ^ m * (m.factorial : ℝ) := by
  have hMeas (i : Fin m) : AEStronglyMeasurable (f i) μ := by
    simpa only [pow_one] using (hMom i 1).1.aestronglyMeasurable
  apply finite_nonnegative_product_moment_bound hm (fun i sample => 1 + f i sample)
    (fun i => aestronglyMeasurable_const.add (hMeas i)) (fun i sample => by linarith only [hf i sample])
  intro i
  exact one_add_factorial_moment_bound (hf i) (hMeas i) m (hMom i m)

theorem filteredGaussian_analytic_envelope_product_bound (k : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < M ∧
      ∀ m : ℕ, 0 < m → ∀ P : Fin m → ℝ[X], (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u : Fin m → ℝ, (∀ i, 2 ≤ u i) →
      Integrable (fun sample => ∏ i : Fin m, (1 + filteredComplexCircleEnvelope (P i) (u i) ρ sample)) gaussianCoefficientMeasure ∧
      (∫ sample, ∏ i : Fin m, (1 + filteredComplexCircleEnvelope (P i) (u i) ρ sample) ∂gaussianCoefficientMeasure) ≤
        (1 + M) * (8 : ℝ) ^ m * (m.factorial : ℝ) := by
  obtain ⟨ρ, M, hρ, hρ₁, hM, hEnvelope⟩ := filteredGaussianComplexProcess_uniform_envelope k
  refine ⟨ρ, M, hρ, hρ₁, hM, ?_⟩
  intro m hm P hP hDegree u hu
  have hSingle (i : Fin m) := (hEnvelope (P i) (hP i) (hDegree i) (u i) (hu i)).2
  have hMeas (i : Fin m) : AEStronglyMeasurable (filteredComplexCircleEnvelope (P i) (u i) ρ) gaussianCoefficientMeasure := by
    simpa only [pow_one] using (hSingle i 1).1.aestronglyMeasurable
  apply finite_nonnegative_product_moment_bound hm
    (fun i sample => 1 + filteredComplexCircleEnvelope (P i) (u i) ρ sample)
    (fun i => aestronglyMeasurable_const.add (hMeas i))
    (fun i sample => by linarith only [filteredComplexCircleEnvelope_nonnegative (P i) (u i) ρ sample])
  intro i
  exact one_add_factorial_moment_bound (filteredComplexCircleEnvelope_nonnegative (P i) (u i) ρ)
    (hMeas i) m (hSingle i m)

end KacFiniteMomentLimitSet
