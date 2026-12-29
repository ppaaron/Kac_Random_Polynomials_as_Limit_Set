import KacSecondMomentLimitSet.GaussianUnitDerivativeCounts
import KacFiniteMomentLimitSet.GaussianCellGrid
import KacFiniteMomentLimitSet.LocalIntervalZeroStability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

def fixedGaussianCellBad (a : ℝ) (m : ℕ) (δ M : ℝ) : Set (ℕ → ℝ) :=
  gaussianEndpointCellBad a (a + 1) δ ∪ gaussianGridJetCellBad a m δ ∪ gaussianUnitDerivativeBad a M

theorem measurableSet_fixedGaussianCellBad (a : ℝ) (m : ℕ) (δ M : ℝ) :
    MeasurableSet (fixedGaussianCellBad a m δ M) :=
  ((measurableSet_gaussianEndpointCellBad _ _ _).union (measurableSet_gaussianGridJetCellBad _ _ _)).union
    (measurableSet_gaussianUnitDerivativeBad _ _)

theorem fixedGaussianCellBad_good_transversality {a δ M : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMesh : M / ((m : ℝ) + 1) ≤ δ)
    {sample : ℕ → ℝ} (hGood : sample ∉ fixedGaussianCellBad a m δ M) :
    δ < |gaussianRegularProcess a sample| ∧ δ < |gaussianRegularProcess (a + 1) sample| ∧
      ∀ x ∈ Icc a (a + 1), |gaussianRegularProcess x sample| ≤ δ →
        δ ≤ |deriv (fun t => gaussianRegularProcess t sample) x| := by
  have hNoEndpoint : sample ∉ gaussianEndpointCellBad a (a + 1) δ := fun h => hGood (Or.inl (Or.inl h))
  have hNoJet : sample ∉ gaussianGridJetCellBad a m δ := fun h => hGood (Or.inl (Or.inr h))
  have hNoDeriv : sample ∉ gaussianUnitDerivativeBad a M := fun h => hGood (Or.inr h)
  have hLeft : δ < |gaussianRegularProcess a sample| := by
    apply lt_of_not_ge
    intro h
    exact hNoEndpoint ⟨⟨0, by decide⟩, by simpa only [endpointCandidateSite, Fin.val_zero, if_pos rfl] using h⟩
  have hRight : δ < |gaussianRegularProcess (a + 1) sample| := by
    apply lt_of_not_ge
    intro h
    exact hNoEndpoint ⟨⟨1, by decide⟩, by simpa only [endpointCandidateSite, if_neg (by norm_num : ¬(1 : ℕ) = 0)] using h⟩
  refine ⟨hLeft, hRight, ?_⟩
  intro x hx hValue
  apply le_of_not_gt
  intro hDerivative
  have hBounds (t : ℝ) (ht : t ∈ Icc a (a + 1)) :
      |deriv (fun u => gaussianRegularProcess u sample) t| ≤ M ∧
      |deriv (deriv (fun u => gaussianRegularProcess u sample)) t| ≤ M :=
    ⟨le_of_not_gt (fun h => hNoDeriv ⟨t, ht, Or.inl h⟩), le_of_not_gt (fun h => hNoDeriv ⟨t, ht, Or.inr h⟩)⟩
  have hCD : ContDiff ℝ 2 (fun t => gaussianRegularProcess t sample) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact (gaussianRegularProcess_analytic sample t (mem_univ t)).contDiffAt
  obtain ⟨j, hVal, hDer⟩ := exists_unitGridPoint_small_jet hCD hx hM hMesh hBounds hValue hDerivative.le
  exact hNoJet ⟨j, hVal, hDer⟩

theorem fixedGaussianCellBad_good_root_stability {a δ M : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMesh : M / ((m : ℝ) + 1) ≤ δ)
    {sample : ℕ → ℝ} (hGood : sample ∉ fixedGaussianCellBad a m δ M)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a (a + 1)))
    (hValue : ∀ x ∈ Icc a (a + 1), |gaussianRegularProcess x sample - g x| < δ)
    (hDerivative : ∀ x ∈ Icc a (a + 1), |deriv (fun t => gaussianRegularProcess t sample) x - deriv g x| < δ) :
    {x | x ∈ Icc a (a + 1) ∧ gaussianRegularProcess x sample = 0}.ncard =
      {x | x ∈ Icc a (a + 1) ∧ g x = 0}.ncard := by
  have hh := fixedGaussianCellBad_good_transversality hδ hM hMesh hGood
  exact local_interval_ncard_eq_of_small_value_derivative_perturbation hδ
    (gaussianRegularProcess_continuous sample).continuousOn hg hh.1 hh.2.1 hValue hDerivative hh.2.2

end KacSecondMomentLimitSet
