import KacSecondMomentLimitSet.SeparatedGaussianFrames

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix Finset KacLimitSet2611 KacFiniteMomentLimitSet Set
open scoped BigOperators RealInnerProductSpace

namespace KacSecondMomentLimitSet

theorem gaussian_fixed_separated_jets_small_box {m : ℕ} (u : Fin m → ℝ)
    (hSep : ∀ i j, 32 * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|)
    {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianCoefficientMeasure.real {sample | ∀ i,
      |gaussianRegularProcess (u i) sample| ≤ ε ∧ |gaussianRegularDeriv (u i) sample| ≤ ε} ≤
        (8 * ε ^ 2) ^ m := by
  classical
  let t (p : Fin m × Bool) : ℝ ⊕ ℝ := if p.2 = true then Sum.inr (u p.1) else Sum.inl (u p.1)
  let F (sample : ℕ → ℝ) (p : Fin m × Bool) := gaussianJet (t p) sample
  have hF : Measurable F := measurable_pi_lambda _ (fun p => measurable_gaussianJet (t p))
  have hMean (p : Fin m × Bool) : (∫ sample, F sample p ∂gaussianCoefficientMeasure) = 0 := by
    rcases p with ⟨i, b⟩
    cases b
    · exact gaussianRegularProcess_mean (u i)
    · exact gaussianRegularDeriv_mean (u i)
  obtain ⟨hC, hDet⟩ := separatedJetCovariance_uniform_nondegeneracy u hSep
  have hCov (p q : Fin m × Bool) :
      covariance (fun sample => F sample p) (fun sample => F sample q) gaussianCoefficientMeasure =
        separatedJetCovariance u p q := by
    have hp := gaussianJetL2_ae (t p)
    have hq := gaussianJetL2_ae (t q)
    rw [← covariance_congr_ae_real hp hq, l2_covariance_eq,
      integral_congr_ae hp, integral_congr_ae hq, hMean, hMean, zero_mul, sub_zero]
    rfl
  have hLaw := (gaussian_centered_vector_map_eq_multivariate (gaussianJet_finiteJoint t)
    hMean hC.posSemidef hCov).trans (multivariateGaussian_zero_map_eq_centeredGaussianPDF hC)
  have hDet' : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ (separatedJetCovariance u).det := by
    rw [← pow_mul, Nat.mul_comm m 2]
    exact hDet
  have hBox := measureReal_small_box_of_centeredGaussianPDF hF hC hLaw
    (by positivity : 0 < (1 / 2 : ℝ) ^ m) hDet' hε
  have hEvent : {sample | ∀ p, |F sample p| ≤ ε} =
      {sample | ∀ i, |gaussianRegularProcess (u i) sample| ≤ ε ∧ |gaussianRegularDeriv (u i) sample| ≤ ε} := by
    ext sample
    simp only [F, t, Set.mem_setOf_eq, Prod.forall, Bool.forall_bool, Bool.false_eq_true,
      if_false, if_true, gaussianJet, Sum.elim_inl, Sum.elim_inr]
  rw [hEvent] at hBox
  refine hBox.trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hPow : (2 * ε) ^ (m * 2) = ((2 * ε) ^ 2) ^ m := by
    rw [← pow_mul, Nat.mul_comm m 2]
  rw [← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, hPow, ← mul_pow]
  congr 1
  ring

end KacSecondMomentLimitSet
