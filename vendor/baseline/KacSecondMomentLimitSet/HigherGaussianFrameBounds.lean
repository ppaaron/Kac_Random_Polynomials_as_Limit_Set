import KacSecondMomentLimitSet.SechDerivativePolynomials
import KacSecondMomentLimitSet.GaussianAbsoluteFrameMoment
import KacFiniteMomentLimitSet.GaussianSechHigherJets
import KacFiniteMomentLimitSet.SamplingKernelBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 KacFiniteMomentLimitSet Finset
open scoped BigOperators RealInnerProductSpace

namespace KacSecondMomentLimitSet

theorem gaussian_higher_jet_covariance_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℕ, p ≤ k → q ≤ k → ∀ u v : ℝ, 0 < u → 0 < v →
      |⟪gaussianSechHigherJetL2 p u, gaussianSechHigherJetL2 q v⟫| ≤ C * Real.exp (-|u - v|) := by
  choose C hC hBound using gaussianSpectralJet_exponential_decay
  let M := ∑ r ∈ range (2 * k + 1), C r
  have hM : 0 < M := sum_pos' (fun r _ => (hC r).le) ⟨0, mem_range.mpr (by omega), hC 0⟩
  refine ⟨M, hM, ?_⟩
  intro p q hp hq u v hu hv
  have hIndex : p + q ∈ range (2 * k + 1) := mem_range.mpr (by omega)
  have hCM : C (p + q) ≤ M := single_le_sum (fun r _ => (hC r).le) hIndex
  have hNorm : |⟪gaussianSechHigherJetL2 p u, gaussianSechHigherJetL2 q v⟫| =
      ‖gaussianSpectralJet (p + q) (u - v)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, gaussianSechHigherJetL2_inner_spectral p q hu hv,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hNorm]
  exact (hBound (p + q) (u - v)).trans
    (mul_le_mul_of_nonneg_right hCM (Real.exp_pos _).le)

theorem gaussian_higher_jet_frame_exponential_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : Fin m → ℕ), (∀ i, r i ≤ k) →
      ∀ (u : Fin m → ℝ) (L : ℝ), 0 < L → (∀ i, 0 < u i) →
      (∀ i j, L * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|) →
      Integrable (fun sample => Real.exp (∑ i, |gaussianSechHigherJetL2 (r i) (u i) sample|)) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp (∑ i, |gaussianSechHigherJetL2 (r i) (u i) sample|) ∂gaussianCoefficientMeasure) ≤
        2 * (2 : ℝ) ^ m * Real.exp (C * (1 + 2 / L) * m / 2) := by
  obtain ⟨C, hC, hDecay⟩ := gaussian_higher_jet_covariance_decay k
  refine ⟨C, hC, ?_⟩
  intro m r hr u L hL hu hSep
  let v (i : Fin m) := gaussianSechHigherJetL2 (r i) (u i)
  have hRow (i : Fin m) : (∑ j, |⟪v i, v j⟫|) ≤ C * (1 + 2 / L) := by
    calc
      _ ≤ ∑ j : Fin m, C * Real.exp (-L * |(i.val : ℝ) - (j.val : ℝ)|) := by
        apply sum_le_sum
        intro j _
        exact (hDecay (r i) (r j) (hr i) (hr j) (u i) (u j) (hu i) (hu j)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hSep i j])) hC.le)
      _ = C * ∑ j : Fin m, Real.exp (-L * |(i.val : ℝ) - (j.val : ℝ)|) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (exponential_sampling_row_budget i hL) hC.le
  have hGaussian (c : Fin m → ℝ) :
      HasGaussianLaw (fun sample => ∑ i, c i * v i sample) gaussianCoefficientMeasure := by
    let A : (Fin m → ℝ) →L[ℝ] ℝ := ∑ i, c i • ContinuousLinearMap.proj i
    have hh := (gaussianSechHigherJetL2_finiteJoint r u).map A
    convert hh using 1
    funext sample
    simp only [A, v, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply]
  simpa only [Fintype.card_fin] using gaussian_l2_absolute_frame_exponential_bound v hGaussian
    (fun i => gaussianSechHigherJetL2_mean (r i) (hu i)) (C * (1 + 2 / L)) hRow

end KacSecondMomentLimitSet
