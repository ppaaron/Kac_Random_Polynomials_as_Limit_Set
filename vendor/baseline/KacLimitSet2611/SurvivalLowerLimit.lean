import KacLimitSet2611.SurvivalRecurrence
import KacLimitSet2611.HarmonicDivergence
import KacLimitSet2611.LowerLimit

/-! End-to-end lower-limit assembly from an explicit analytic survival estimate.
The iid regeneration and rectangle bridges are proved. The named estimate below
is a quantitative input, not an assertion that the cone-exit estimate is proved. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KacLimitSet2611

/-- The remaining analytic estimate for the nonconstant-magnitude branch.
For each admissible deterministic sign and each strictly positive starting point,
the open-quadrant survival probability eventually dominates c/(n+1), c>0. -/
def CoefficientSurvivalEstimate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ξ : ℕ → Ω → ℝ) : Prop :=
  ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
    0 < μ {ω | 0 < (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
      0 < (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2} →
    ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c / ((n : ℝ)+1)) ≤
        μ {ω | openQuadrantSurvival
          (fun j => pairedNoise σ (ξ (2*j+1) ω) (ξ (2*j) ω)) (r,r) n}

/-- Lower limits from an open-quadrant divergence input; no recurrence hypothesis remains. -/
theorem ae_lower_limits_of_iid_open_survival_divergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} {σ r : ℝ}
    (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1) (hσ : σ ≠ 0)
    (hp : 0 < μ {ω | r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
      r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2})
    (hdiv : ∑' n, μ {ω | openQuadrantSurvival
      (fun j => pairedNoise σ (ξ (2*j+1) ω) (ξ (2*j) ω)) (r,r) n} = ⊤)
    (hinner : ∀ᵐ ω ∂μ,
      Tendsto (normalizedRootCount (fun j => ξ j ω) (Set.Icc (-1) 1))
        atTop (𝓝 (1 / Real.pi))) :
    ∀ᵐ ω ∂μ, liminf (normalizedRootCount (fun j => ξ j ω) Set.univ) atTop = 1 / Real.pi ∧
      liminf (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) atTop = 0 :=
  ae_lower_limits_of_iid_recurrence hm hi hid hsecond hσ
    (ae_pairedLindley_recurrent_of_open_survival_divergence hm hi hid σ hp hdiv) hinner

/-- The closed-origin route covers atomic coefficient laws without an interior reset premise. -/
theorem ae_lower_limits_of_iid_closed_survival_divergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} {σ : ℝ}
    (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1) (hσ : σ ≠ 0)
    (hdiv : ∑' n, μ {ω | quadrantSurvival
      (fun j => pairedNoise σ (ξ (2*j+1) ω) (ξ (2*j) ω)) (0,0) n} = ⊤)
    (hinner : ∀ᵐ ω ∂μ,
      Tendsto (normalizedRootCount (fun j => ξ j ω) (Set.Icc (-1) 1))
        atTop (𝓝 (1 / Real.pi))) :
    ∀ᵐ ω ∂μ, liminf (normalizedRootCount (fun j => ξ j ω) Set.univ) atTop = 1 / Real.pi ∧
      liminf (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) atTop = 0 :=
  ae_lower_limits_of_iid_recurrence hm hi hid hsecond hσ
    (ae_pairedLindley_recurrent_of_closed_survival_divergence hm hi hid σ hdiv) hinner

/-- One fixed sign yields almost-sure infinite returns from the quantitative analytic input. -/
theorem iid_nonconstant_recurrent_of_survival_estimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r)
    (hestimate : CoefficientSurvivalEstimate μ ξ) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ ∀ᵐ ω ∂μ, ∃ᶠ m in atTop,
      pairedLindley (fun j => σ * ξ (2*j+1) ω) (fun j => σ * ξ (2*j) ω) (m+1) = (0,0) := by
  obtain ⟨σ,hσ,hpos⟩ := iid_nonconstant_fixed_sign hm hi hid hsecond hnonconst
  have hpos0 : 0 < μ {ω | 0 < (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
      0 < (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2} := by
    simpa only [pairedNoise, Nat.mul_zero, Nat.zero_add] using hpos 0
  obtain ⟨r,hr,hp⟩ := exists_positive_reset_threshold hpos0
  obtain ⟨c,hc,hbound⟩ := hestimate σ hσ hpos0 r hr
  exact ⟨σ,hσ,ae_pairedLindley_recurrent_of_open_survival_divergence hm hi hid σ hp
    (tsum_eq_top_of_eventual_harmonic_lower_bound hc hbound)⟩

/-- A probability-one event of genuine odd-degree nonzero polynomials with no exterior roots. -/
theorem ae_odd_no_exterior_subsequence_of_survival_estimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r)
    (hestimate : CoefficientSurvivalEstimate μ ξ) :
    ∀ᵐ ω ∂μ, ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ k, Odd (ν k) ∧
      kacPolynomial (fun j => ξ j ω) (ν k) ≠ 0 ∧
      ∀ x : ℝ, 1 < |x| → ¬ (kacPolynomial (fun j => ξ j ω) (ν k)).IsRoot x := by
  obtain ⟨σ,hσ,hrec⟩ := iid_nonconstant_recurrent_of_survival_estimate hm hi hid hsecond
    hnonconst hestimate
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hne := ae_exists_nonzero_of_iid hm hi hid
    (measure_nonzero_ne_zero_of_integral_sq_eq_one hsecond)
  filter_upwards [hrec,hne] with ω hωret hωne
  exact exists_odd_no_exterior_root_subsequence hσ0 hωne hωret

/-- The exterior lower limit needs no inner root-count strong law. -/
theorem ae_exterior_liminf_zero_of_survival_estimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r)
    (hestimate : CoefficientSurvivalEstimate μ ξ) :
    ∀ᵐ ω ∂μ, liminf (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) atTop = 0 := by
  filter_upwards [ae_odd_no_exterior_subsequence_of_survival_estimate hm hi hid hsecond
    hnonconst hestimate] with ω hω
  obtain ⟨ν,hν,hprops⟩ := hω
  apply liminf_eq_zero_of_nonneg_subsequence_zero
    (Eventually.of_forall (normalizedRootCount_nonneg (fun j => ξ j ω) {x | 1 < |x|})) hν
  intro k
  have hz : realRootCount (kacPolynomial (fun j => ξ j ω) (ν k)) {x | 1 < |x|} = 0 :=
    realRootCount_eq_zero_of_no_roots (A := {x : ℝ | 1 < |x|}) (hprops k).2.2
  simp only [normalizedRootCount, hz, Nat.cast_zero, zero_div]

/-- Both lower limits on one probability-one event, with only the analytic survival bound
and the inner strong law remaining beyond the natural coefficient assumptions. -/
theorem ae_lower_limits_of_iid_nonconstant_survival_estimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r)
    (hestimate : CoefficientSurvivalEstimate μ ξ)
    (hinner : ∀ᵐ ω ∂μ,
      Tendsto (normalizedRootCount (fun j => ξ j ω) (Set.Icc (-1) 1))
        atTop (𝓝 (1 / Real.pi))) :
    ∀ᵐ ω ∂μ, liminf (normalizedRootCount (fun j => ξ j ω) Set.univ) atTop = 1 / Real.pi ∧
      liminf (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) atTop = 0 := by
  obtain ⟨σ,hσ,hrec⟩ := iid_nonconstant_recurrent_of_survival_estimate hm hi hid hsecond
    hnonconst hestimate
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  exact ae_lower_limits_of_iid_recurrence hm hi hid hsecond hσ0 hrec hinner

end KacLimitSet2611
