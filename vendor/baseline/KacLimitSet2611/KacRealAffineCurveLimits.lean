import KacLimitSet2611.RealAffineCurveComponentCount
import KacLimitSet2611.KacPotentialExtremaLimits

/-! The actual affine curve has the half-density limit interval.
The smooth projective compactification and its genus are separate
geometric assertions. -/
open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def normalizedKacRealAffineComponentCount (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((connectedComponentsOfSet (realAffineHyperellipticCurve (kacPolynomial ξ n))).ncard:ℝ)/
    Real.log (n:ℝ)

theorem kacRealAffineComponent_limit_set_of_eventually_separable
    {ξ : ℕ → ℝ}
    (hI : HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+kacCriticalLevel))
    (hp : ∀ᶠ n in atTop, (kacPolynomial ξ n).Separable) :
    {a | MapClusterPt a atTop (normalizedKacRealAffineComponentCount ξ)} =
      Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  let f := normalizedKacRealAffineComponentCount ξ
  let g (n : ℕ) := normalizedRootCount ξ univ n/2
  let e (n : ℕ) := f n-g n
  have hb : IsBoundedUnder (· ≥ ·) atTop (normalizedRootCount ξ univ) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤normalizedRootCount ξ univ n
    exact Eventually.of_forall (normalizedRootCount_nonneg ξ univ)
  have hpos : ∀ᶠ n in atTop, 0<normalizedRootCount ξ univ n := by
    apply eventually_lt_of_lt_liminf _ hb
    rw [hI.1]
    exact one_div_pos.mpr Real.pi_pos
  have he : Tendsto e atTop (𝓝 0) := by
    have hL : Tendsto (fun n : ℕ => (3/2)/Real.log (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    refine squeeze_zero_norm' ?_ hL
    filter_upwards [hp,hpos] with n hn hp₀
    let p := kacPolynomial ξ n
    have hRootCount : 0<p.roots.toFinset.card := by
      by_contra! h
      have hz := Nat.eq_zero_of_le_zero h
      have hc : realRootCount p univ=0 := (realRootCount_univ p).trans hz
      have hnorm : normalizedRootCount ξ univ n=0 := by
        unfold normalizedRootCount
        rw [show realRootCount (kacPolynomial ξ n) univ=0 from hc,Nat.cast_zero,zero_div]
      exact hp₀.ne' hnorm
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hRootCount
    have hRoot := (mem_roots hn.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    have hB := realAffineHyperelliptic_connectedComponentCount_half_error hn ⟨x,hRoot⟩
    unfold e f g normalizedKacRealAffineComponentCount normalizedRootCount
    rw [show ((realRootCount (kacPolynomial ξ n) univ:ℝ)/Real.log (n:ℝ))/2 =
        ((realRootCount (kacPolynomial ξ n) univ:ℝ)/2)/Real.log (n:ℝ) by ring,
      ←sub_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.log_natCast_nonneg n)]
    exact div_le_div_of_nonneg_right hB (Real.log_natCast_nonneg n)
  have hg := (limit_sets_sub_and_div_of_hasKacLimitInterval hI (by norm_num : (0:ℝ)<2)
    (tendsto_const_nhds (x:=(2:ℝ)))).2
  have hEq (a : ℝ) : MapClusterPt a atTop f ↔ MapClusterPt a atTop g := by
    have h := mapClusterPt_sub_tendsto_iff (f:=f) (m:=e) (a:=a) he
    have hh : (fun n => f n-e n)=g := funext (fun _ => sub_sub_cancel _ _)
    rw [hh,add_zero] at h
    exact h.symm
  exact (Set.ext hEq).trans hg

theorem iidKac_ae_realAffineComponent_limit_set_of_noAtoms
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (normalizedKacRealAffineComponentCount ξ)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_ae_separable_of_noAtoms (ν:=ν)] with ξ hL hξ
  exact kacRealAffineComponent_limit_set_of_eventually_separable hL.1 (Eventually.of_forall hξ)

theorem iidKac_symmetric_sign_ae_realAffineComponent_limit_set
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (normalizedKacRealAffineComponentCount ξ)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  obtain ⟨_,hExp,hmean,hsq⟩ := symmetric_sign_ae_signs_and_moments hp hn
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_symmetric_sign_ae_full_degree_and_eventually_separable hp hn] with ξ hL hξ
  exact kacRealAffineComponent_limit_set_of_eventually_separable hL.1
    (hξ.2.mono (fun _ h => (separable_map Complex.ofRealHom).mp h))

end KacLimitSet2611
