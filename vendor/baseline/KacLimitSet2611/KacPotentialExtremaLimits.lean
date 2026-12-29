import KacLimitSet2611.PolynomialPotentialExtrema
import KacLimitSet2611.KacSignSeparability
import KacLimitSet2611.RootCountCenterLimits

/-! Section 5.2 for the nondegenerate extrema of the actual integrated
Kac polynomial, simultaneously for minima and maxima. -/
open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def normalizedKacPotentialExtremaCount
    (ξ : ℕ → ℝ) (rising : Bool) (n : ℕ) : ℝ :=
  ((polynomialPotentialNondegenerateExtrema (kacPolynomial ξ n) rising).ncard:ℝ)/
    Real.log (n:ℝ)

theorem kacPotential_extrema_limit_sets_of_eventually_separable
    {ξ : ℕ → ℝ}
    (hI : HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+kacCriticalLevel))
    (hp : ∀ᶠ n in atTop, (kacPolynomial ξ n).Separable) :
    ∀ rising : Bool, {a | MapClusterPt a atTop (normalizedKacPotentialExtremaCount ξ rising)} =
      Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  intro rising
  let f := normalizedKacPotentialExtremaCount ξ rising
  let g (n : ℕ) := normalizedRootCount ξ univ n/2
  let e (n : ℕ) := f n-g n
  have he : Tendsto e atTop (𝓝 0) := by
    have hT : Tendsto (fun n : ℕ => (1/2)/Real.log (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [hp] with n hn
    have hh := polynomialPotential_extrema_count_half_error hn rising
    unfold e f g normalizedKacPotentialExtremaCount normalizedRootCount
    rw [show ((realRootCount (kacPolynomial ξ n) univ:ℝ)/Real.log (n:ℝ))/2 =
        ((realRootCount (kacPolynomial ξ n) univ:ℝ)/2)/Real.log (n:ℝ) by ring,
      ←sub_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.log_natCast_nonneg n)]
    exact div_le_div_of_nonneg_right hh (Real.log_natCast_nonneg n)
  have hg := (limit_sets_sub_and_div_of_hasKacLimitInterval hI (by norm_num : (0:ℝ)<2)
    (tendsto_const_nhds (x:=(2:ℝ)))).2
  have hEq (a : ℝ) : MapClusterPt a atTop f ↔ MapClusterPt a atTop g := by
    have h := mapClusterPt_sub_tendsto_iff (f:=f) (m:=e) (a:=a) he
    have hh : (fun n => f n-e n)=g := funext (fun _ => sub_sub_cancel _ _)
    rw [hh,add_zero] at h
    exact h.symm
  exact (Set.ext hEq).trans hg

theorem iidKac_ae_potential_extrema_limit_sets_of_noAtoms
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ rising : Bool,
      {a | MapClusterPt a atTop (normalizedKacPotentialExtremaCount ξ rising)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_ae_separable_of_noAtoms (ν:=ν)] with ξ hL hξ
  exact kacPotential_extrema_limit_sets_of_eventually_separable hL.1 (Eventually.of_forall hξ)

theorem iidKac_symmetric_sign_ae_potential_extrema_limit_sets
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ rising : Bool,
      {a | MapClusterPt a atTop (normalizedKacPotentialExtremaCount ξ rising)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  obtain ⟨_,hExp,hmean,hsq⟩ := symmetric_sign_ae_signs_and_moments hp hn
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_symmetric_sign_ae_full_degree_and_eventually_separable hp hn] with ξ hL hξ
  exact kacPotential_extrema_limit_sets_of_eventually_separable hL.1
    (hξ.2.mono (fun _ h => (separable_map Complex.ofRealHom).mp h))

end KacLimitSet2611
