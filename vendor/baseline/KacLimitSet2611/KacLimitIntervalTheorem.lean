import KacLimitSet2611.KacRootCountIncrement
import KacLimitSet2611.BoundedGapSubsequence

/-! Theorem 1.2, including the subsequence and tail-closure conclusions,
for distinct real roots on one probability-one event. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

/-- The two endpoints, all increasing-subsequence limits, and the
intersection of tail closures starting at degree two. -/
def HasKacLimitInterval (x : ℕ → ℝ) (l u : ℝ) : Prop :=
  liminf x atTop=l ∧ limsup x atTop=u ∧
    (∀ a : ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)) ↔ a∈Icc l u) ∧
    (⋂ M : ℕ, ⋂ (_ : 2≤M), closure (x '' Ici M))=Icc l u

private theorem tail_closure_from_degree_two {x : ℕ → ℝ} :
    (⋂ M : ℕ, ⋂ (_ : 2≤M), closure (x '' Ici M))=(⋂ M : ℕ, closure (x '' Ici M)) := by
  ext a
  simp only [mem_iInter]
  constructor
  · intro h M
    have hsub : Ici (max M 2) ⊆ Ici M := Ici_subset_Ici.mpr (le_max_left _ _)
    exact closure_mono (image_mono hsub) (h (max M 2) (le_max_right _ _))
  · exact fun h M _ => h M

theorem hasKacLimitInterval_of_endpoints_and_increments {x : ℕ → ℝ} {l u : ℝ}
    (hlo : ∀ n, 0≤x n) (hu : u≠0) (hl : liminf x atTop=l) (hh : limsup x atTop=u)
    (hstep : Tendsto (fun n => |x (n+1)-x n|) atTop (𝓝 0)) :
    HasKacLimitInterval x l u := by
  have hB₀ : IsBoundedUnder (· ≥ ·) atTop x := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤x n
    exact Eventually.of_forall hlo
  have hB₁ := isBoundedUnder_le_of_real_limsup_ne_zero (hh.trans_ne hu)
  refine ⟨hl,hh,fun a => ?_,?_⟩
  · simpa only [hl,hh] using exists_subsequence_tendsto_iff hB₀ hB₁ hstep a
  · rw [tail_closure_from_degree_two,tail_closure_inter_eq_Icc hB₀ hB₁ hstep,hl,hh]

theorem iidKac_theorem_one_two
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi)
        (1/Real.pi+kacCriticalLevel) ∧
      HasKacLimitInterval (normalizedRootCount ξ {x | 1 < |x|}) 0 kacCriticalLevel := by
  filter_upwards [iidKac_endpoint_limits_of_finite_absolute_exponential_moment hExp hme hsq,
    iidKac_count_increments_of_finite_absolute_exponential_moment hExp hme hsq] with ξ hlim hdiff
  have hπ : 0<1/Real.pi := div_pos zero_lt_one Real.pi_pos
  have hc := hπ.trans kacCriticalLevel_gt
  exact ⟨hasKacLimitInterval_of_endpoints_and_increments (normalizedRootCount_nonneg ξ univ)
    (add_pos hπ hc).ne' hlim.1.1 hlim.1.2 hdiff.2.2,
    hasKacLimitInterval_of_endpoints_and_increments (normalizedRootCount_nonneg ξ _)
      hc.ne' hlim.2.1 hlim.2.2 hdiff.1.2⟩

/-- Every deterministic bounded-gap sample has every whole-line
subsequential limit in Theorem 1.2. -/
theorem iidKac_boundedGap_limit_set_of_finite_absolute_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ (φ : ℕ → ℕ) (D : ℕ), StrictMono φ →
      (∀ k, φ (k+1)≤φ k+D) → ∀ a : ℝ,
        MapClusterPt a atTop (normalizedRootCount ξ univ ∘ φ) ↔
          a∈Icc (1/Real.pi) (1/Real.pi+kacCriticalLevel) := by
  filter_upwards [iidKac_theorem_one_two hExp hme hsq,
    iidKac_count_increments_of_finite_absolute_exponential_moment hExp hme hsq] with ξ hlim hstep
  intro φ D hφ hD a
  rw [mapClusterPt_boundedGap_iff hφ hD hstep.2.2]
  constructor
  · intro ha
    exact (hlim.1.2.2.1 a).mp ha.tendsto_subseq
  · intro ha
    obtain ⟨ψ,hψ,h⟩ := (hlim.1.2.2.1 a).mpr ha
    exact h.mapClusterPt.of_comp hψ.tendsto_atTop

end KacLimitSet2611
