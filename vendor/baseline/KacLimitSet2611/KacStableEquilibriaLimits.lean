import KacLimitSet2611.PolynomialStableEquilibria
import KacLimitSet2611.KacPotentialExtremaLimits

/-! The stable equilibria of the original polynomial ODE have the
normalized count of the nondegenerate minima on eventual simple degrees. -/
open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def normalizedKacStableEquilibriumCount (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ({a : ℝ | IsPolynomialAsymptoticallyStableEquilibrium (kacPolynomial ξ n) a}.ncard:ℝ)/
    Real.log (n:ℝ)

theorem kacStableEquilibrium_limit_set_of_eventually_separable {ξ : ℕ → ℝ}
    (hI : HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+kacCriticalLevel))
    (hp : ∀ᶠ n in atTop, (kacPolynomial ξ n).Separable) :
    {a | MapClusterPt a atTop (normalizedKacStableEquilibriumCount ξ)} =
      Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  have hEq : normalizedKacStableEquilibriumCount ξ =ᶠ[atTop]
      normalizedKacPotentialExtremaCount ξ true := by
    filter_upwards [hp] with n hn
    have he : {a : ℝ | IsPolynomialAsymptoticallyStableEquilibrium (kacPolynomial ξ n) a} =
        polynomialPotentialNondegenerateExtrema (kacPolynomial ξ n) true :=
      Set.ext (isPolynomialAsymptoticallyStableEquilibrium_iff_nondegenerate_minimum hn)
    simp only [normalizedKacStableEquilibriumCount,normalizedKacPotentialExtremaCount,he]
  have hC (a : ℝ) : MapClusterPt a atTop (normalizedKacStableEquilibriumCount ξ) ↔
      MapClusterPt a atTop (normalizedKacPotentialExtremaCount ξ true) := by
    unfold MapClusterPt
    rw [Filter.map_congr hEq]
  exact (Set.ext hC).trans (kacPotential_extrema_limit_sets_of_eventually_separable hI hp true)

theorem iidKac_ae_stable_equilibrium_limit_set_of_noAtoms
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (normalizedKacStableEquilibriumCount ξ)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_ae_separable_of_noAtoms (ν:=ν)] with ξ hL hξ
  exact kacStableEquilibrium_limit_set_of_eventually_separable hL.1 (Eventually.of_forall hξ)

theorem iidKac_symmetric_sign_ae_stable_equilibrium_limit_set
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (normalizedKacStableEquilibriumCount ξ)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  obtain ⟨_,hExp,hmean,hsq⟩ := symmetric_sign_ae_signs_and_moments hp hn
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_symmetric_sign_ae_full_degree_and_eventually_separable hp hn] with ξ hL hξ
  exact kacStableEquilibrium_limit_set_of_eventually_separable hL.1
    (hξ.2.mono (fun _ h => (separable_map Complex.ofRealHom).mp h))

end KacLimitSet2611
