import KacFiniteMomentLimitSet.FilteredGaussianJets
import KacFiniteMomentLimitSet.FilteredDerivativeFilter

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem filteredGaussianJetL2_mean (P : ℝ[X]) (t : ℝ ⊕ ℝ) :
    (∫ ω, filteredGaussianJetL2 P t ω ∂gaussianCoefficientMeasure) = 0 := by
  rcases t with u | u
  · exact filteredGaussianProcessL2_mean P u
  · exact filteredGaussianDerivativeL2_mean P u

theorem filteredGaussianJetL2_uniform_representation (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ t : ℝ ⊕ ℝ, 2 ≤ t.elim id id →
      ∃ Q : ℝ[X], ∃ c : ℝ, Q ≠ 0 ∧ Q.natDegree ≤ k + 1 ∧ 0 < c ∧ c ≤ B ∧
        filteredGaussianJetL2 P t = c • filteredGaussianProcessL2 Q (t.elim id id) := by
  obtain ⟨A, hA, hScalar⟩ := filteredDerivativeScalar_uniform_bound k
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro P hP hDegree t ht
  rcases t with u | u
  · refine ⟨P, 1, hP, by omega, zero_lt_one, le_max_left _ _, ?_⟩
    simp only [filteredGaussianJetL2, Sum.elim_inl, id_eq, one_smul]
  · refine ⟨filteredDerivativePolynomial P u, filteredDerivativeScalar P u,
      filteredDerivativePolynomial_nonzero hP u, filteredDerivativePolynomial_degree k hDegree u,
      (hScalar P hP hDegree u ht).1, ((hScalar P hP hDegree u ht).2).trans (le_max_right _ _), ?_⟩
    exact filteredGaussianDerivativeL2_eq_filtered hP ht

theorem filteredGaussianJet_covariance_uniform_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℝ[X], P ≠ 0 → Q ≠ 0 → P.natDegree ≤ k → Q.natDegree ≤ k →
      ∀ t s : ℝ ⊕ ℝ, 2 ≤ t.elim id id → 2 ≤ s.elim id id →
      |covariance (filteredGaussianJet P t) (filteredGaussianJet Q s) gaussianCoefficientMeasure| ≤
        C * Real.exp (-|t.elim id id - s.elim id id|) := by
  obtain ⟨B, hB, hRep⟩ := filteredGaussianJetL2_uniform_representation k
  obtain ⟨C, hC, hDecay⟩ := filteredGaussianProcessL2_covariance_uniform_decay (k + 1)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  refine ⟨C * B ^ 2, mul_pos hC (sq_pos_of_pos hB₀), ?_⟩
  intro P Q hP hQ hPk hQk t s ht hs
  obtain ⟨R, c, hR, hRk, hc, hcB, hRep₁⟩ := hRep P hP hPk t ht
  obtain ⟨S, d, hS, hSk, hd, hdB, hRep₂⟩ := hRep Q hQ hQk s hs
  have hCov : covariance (filteredGaussianJet P t) (filteredGaussianJet Q s) gaussianCoefficientMeasure =
      c * d * covariance (filteredGaussianProcessL2 R (t.elim id id))
        (filteredGaussianProcessL2 S (s.elim id id)) gaussianCoefficientMeasure := by
    rw [covariance_congr_ae_real (filteredGaussianJetL2_ae hP ht).symm (filteredGaussianJetL2_ae hQ hs).symm,
      l2_covariance_eq, filteredGaussianJetL2_mean, zero_mul, sub_zero,
      hRep₁, hRep₂, real_inner_smul_left, real_inner_smul_right,
      l2_covariance_eq, filteredGaussianProcessL2_mean, zero_mul, sub_zero]
    ring
  rw [hCov, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hd]
  have hProduct : c * d ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul hcB hdB hd.le hB₀.le
  have h := mul_le_mul hProduct (hDecay R S hR hS hRk hSk (t.elim id id) (s.elim id id) ht hs)
    (abs_nonneg _) (sq_nonneg B)
  exact h.trans_eq (by ring)

end KacFiniteMomentLimitSet
