import KacLimitSet2611.RealHyperellipticInfinityNeighborhood
import KacLimitSet2611.RealHyperellipticFiniteChartComponents
import KacLimitSet2611.FiniteOpenComponentComparison
import KacLimitSet2611.KacRealAffineCurveLimits

/-! Gluing the reciprocal chart changes the real component count by
at most four. The compact model therefore has the same limit interval
as its real affine chart. -/
open Filter MeasureTheory Polynomial Set Topology
open scoped Topology

namespace KacLimitSet2611

theorem realHyperellipticCompactComponentCount_compare_affine
    {p : ℝ[X]} (hp : p.Separable) (hR : ∃ a, p.IsRoot a) :
    let C := (connectedComponentsOfSet (univ : Set (RealHyperellipticTwoChartSpace p))).ncard
    let A := (connectedComponentsOfSet (realAffineHyperellipticCurve p)).ncard
    C≤A ∧ A≤C+4 := by
  obtain ⟨hFin,hCard⟩ := finite_and_count_realHyperellipticFiniteChart_components hp hR
  obtain ⟨V,hV,hUV,hHit,W,hW,hWU,hCover⟩ := exists_realHyperelliptic_open_infinity_cover hp.ne_zero
  have hU := (isOpenEmbedding_realHyperellipticFiniteChart p).isOpen_range
  have h := connectedComponentCount_compare_open_cover hU hV hUV hFin hHit W hW hWU hCover
  rwa [hCard] at h

theorem realHyperellipticCompactComponentCount_half_error
    {p : ℝ[X]} (hp : p.Separable) (hR : ∃ a, p.IsRoot a) :
    |((connectedComponentsOfSet (univ : Set (RealHyperellipticTwoChartSpace p))).ncard:ℝ)-
      (realRootCount p univ:ℝ)/2|≤11/2 := by
  let C := (connectedComponentsOfSet (univ : Set (RealHyperellipticTwoChartSpace p))).ncard
  let A := (connectedComponentsOfSet (realAffineHyperellipticCurve p)).ncard
  obtain ⟨hCA,hAC⟩ := realHyperellipticCompactComponentCount_compare_affine hp hR
  have hA := realAffineHyperelliptic_connectedComponentCount_half_error hp hR
  change |(A:ℝ)-(realRootCount p univ:ℝ)/2|≤3/2 at hA
  change |(C:ℝ)-(realRootCount p univ:ℝ)/2|≤11/2
  have h₁ : (C:ℝ)≤A := by exact_mod_cast hCA
  have h₂ : (A:ℝ)≤(C:ℝ)+4 := by exact_mod_cast hAC
  rw [abs_le] at hA ⊢
  constructor <;> linarith only [h₁,h₂,hA.1,hA.2]

noncomputable def normalizedKacRealCompactComponentCount (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((connectedComponentsOfSet (univ : Set (RealHyperellipticTwoChartSpace (kacPolynomial ξ n)))).ncard:ℝ)/
    Real.log (n:ℝ)

private theorem kacPolynomial_eventually_has_root_of_limit_interval {ξ : ℕ → ℝ}
    (h : HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+kacCriticalLevel)) :
    ∀ᶠ n in atTop, ∃ x, (kacPolynomial ξ n).IsRoot x := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (normalizedRootCount ξ univ) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤normalizedRootCount ξ univ n
    exact Eventually.of_forall (normalizedRootCount_nonneg ξ univ)
  have ht : ∀ᶠ n in atTop, 0<normalizedRootCount ξ univ n :=
    eventually_lt_of_lt_liminf (h.1 ▸ one_div_pos.mpr Real.pi_pos) hb
  filter_upwards [ht] with n hn
  have hN : (kacPolynomial ξ n).roots.toFinset.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hZ
    have hz := Nat.eq_zero_of_le_zero hZ
    simp only [normalizedRootCount,realRootCount_univ,hz,Nat.cast_zero,zero_div,
      lt_self_iff_false] at hn
  obtain ⟨x,hx⟩ := hN
  exact ⟨x,isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)⟩

theorem kacRealCompactComponent_limit_set_of_eventually_separable
    {ξ : ℕ → ℝ}
    (hI : HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+kacCriticalLevel))
    (hp : ∀ᶠ n in atTop, (kacPolynomial ξ n).Separable) :
    {a | MapClusterPt a atTop (normalizedKacRealCompactComponentCount ξ)} =
      Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  let f := normalizedKacRealCompactComponentCount ξ
  let g := normalizedKacRealAffineComponentCount ξ
  have hT : Tendsto (fun n => f n-g n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop tendsto_log_natCast_atTop
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hp,kacPolynomial_eventually_has_root_of_limit_interval hI] with n hn hR
    obtain ⟨h₁,h₂⟩ := realHyperellipticCompactComponentCount_compare_affine hn hR
    unfold f g normalizedKacRealCompactComponentCount normalizedKacRealAffineComponentCount
    rw [←sub_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.log_natCast_nonneg n)]
    refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg n)
    rw [abs_le]
    have h₁' : (_:ℝ)≤_ := Nat.cast_le.mpr h₁
    have h₂' : (_:ℝ)≤_ := Nat.cast_le.mpr h₂
    push_cast at h₂'
    constructor <;> linarith only [h₁',h₂']
  have hEq (a : ℝ) : MapClusterPt a atTop f ↔ MapClusterPt a atTop g := by
    have h := mapClusterPt_sub_tendsto_iff (f:=f) (m:=fun n => f n-g n) (a:=a) hT
    have he : (fun n => f n-(f n-g n))=g := funext (fun _ => sub_sub_cancel _ _)
    rw [he,add_zero] at h
    exact h.symm
  exact (Set.ext hEq).trans (kacRealAffineComponent_limit_set_of_eventually_separable hI hp)

theorem iidKac_ae_realCompactComponent_limit_set_of_noAtoms
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (normalizedKacRealCompactComponentCount ξ)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_ae_separable_of_noAtoms (ν:=ν)] with ξ hL hξ
  exact kacRealCompactComponent_limit_set_of_eventually_separable hL.1 (Eventually.of_forall hξ)

theorem iidKac_symmetric_sign_ae_realCompactComponent_limit_set
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (normalizedKacRealCompactComponentCount ξ)} =
        Icc ((1/Real.pi)/2) ((1/Real.pi+kacCriticalLevel)/2) := by
  obtain ⟨_,hExp,hmean,hsq⟩ := symmetric_sign_ae_signs_and_moments hp hn
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq,
    iidKac_symmetric_sign_ae_full_degree_and_eventually_separable hp hn] with ξ hL hξ
  exact kacRealCompactComponent_limit_set_of_eventually_separable hL.1
    (hξ.2.mono (fun _ h => (separable_map Complex.ofRealHom).mp h))

end KacLimitSet2611
