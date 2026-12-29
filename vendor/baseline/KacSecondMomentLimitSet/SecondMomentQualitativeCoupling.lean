import KacSecondMomentLimitSet.ClippedResidualPrefixTail
import KacSecondMomentLimitSet.ClippedCouplingLift
import KacSecondMomentLimitSet.PowerPrefixQualitative
import KacSecondMomentLimitSet.SignedPrefixEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem second_moment_qualitative_signed_path_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ᶠ n : ℕ in atTop, Q.real (signedPrefixFailure β u n) ≤ ε := by
  have hVariance := second_moment_clipped_variance_tendsto_one hM hMean hSecond
  obtain ⟨B, hB, hV, hSmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((hVariance.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      ((second_moment_clippedResidual_second_tendsto_zero hM hMean hSecond).eventually
        (eventually_le_nhds (by positivity : (0 : ℝ) < ε * u ^ 2 / 64))))).exists
  letI := clippedStandardLaw_probability (ν := ν) B
  have hUnit := clipped_standard_unit_moments hB hV
  have hThird : Integrable (fun x : ℝ => |x| ^ (2 + (1 : ℝ))) (clippedStandardLaw ν B) := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using clipped_standard_finite_third_moment hB hV
  obtain ⟨ρ, η, hη, hη₁, μ, hμ, X, G, hX, hG, hApprox⟩ :=
    exists_kacSignedPowerPrefixCoupling_of_fractional_moment (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 1) hThird hUnit.1 hUnit.2
  letI : IsProbabilityMeasure μ := hμ
  let Ω := KacBlockPairPath (weakCouplingBlockLength ρ) × KacBlockPairPath (weakCouplingBlockLength ρ)
  have hNear := power_prefix_coupling_small_failure X G hX.measurable hG.measurable
    hη hη₁ hApprox β hβ (half_pos hu)
  obtain ⟨R, hR, hFirst, hSecondLaw, hEq⟩ := lift_clipped_coefficient_path B X hX
  letI : IsProbabilityMeasure R := hR
  let F (z : Ω × (ℕ → ℝ)) := (z.2, G z.1)
  have hF : Measurable F := measurable_snd.prodMk (hG.measurable.comp measurable_fst)
  let Q := R.map F
  have hRFst : MeasurePreserving (Prod.fst : Ω × (ℕ → ℝ) → Ω) R μ := ⟨measurable_fst, hFirst⟩
  have hRSnd : MeasurePreserving (Prod.snd : Ω × (ℕ → ℝ) → (ℕ → ℝ)) R (iidCoefficientMeasure ν) :=
    ⟨measurable_snd, hSecondLaw⟩
  refine ⟨Q, Measure.isProbabilityMeasure_map hF.aemeasurable, ?_, ?_, ?_⟩
  · change (R.map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    exact hSecondLaw
  · change (R.map F).map Prod.snd = _
    rw [Measure.map_map measurable_snd hF]
    change R.map (G ∘ Prod.fst) = _
    rw [← Measure.map_map hG.measurable measurable_fst, hFirst]
    exact hG.map_eq
  · filter_upwards [hNear.eventually (eventually_le_nhds (half_pos hε)), eventually_ge_atTop (1 : ℕ)]
      with n hNearN hn
    let A : Set Ω := {ω | ∃ j ≤ n, ∃ σ : Bool,
      (u / 2) * Real.sqrt (n : ℝ) ≤ |kacSignedPrefixDifference (X ω) (G ω) (β σ) j|}
    let E : Set (ℕ → ℝ) := {ξ | ∃ j ≤ n, ∃ σ : Bool,
      (u / 2) * Real.sqrt (n : ℝ) ≤ |∑ i ∈ range j, (β σ) ^ i * clippedResidual ν B (ξ i)|}
    have hResN : (iidCoefficientMeasure ν).real E ≤ ε / 2 := by
      have ht := signed_clipped_residual_prefix_tail hM hMean hB hV β hβ (half_pos hu)
        (by omega : 0 < n)
      refine ht.trans ?_
      apply (div_le_iff₀ (sq_pos_of_pos (half_pos hu))).mpr
      have hPos := mul_pos hε (sq_pos_of_pos hu)
      nlinarith only [hSmall, hPos]
    have hSub : F ⁻¹' signedPrefixFailure β u n ≤ᵐ[R]
        (((Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' E)) : Set (Ω × (ℕ → ℝ))) := by
      filter_upwards [hEq] with z hz
      intro hzBad
      have hTri := signed_prefix_failure_triangle β u n z.2 (X z.1) (G z.1) hzBad
      rcases hTri with hResidual | hGaussian
      · apply Or.inr
        simpa only [signedPrefixFailure, Set.mem_setOf_eq, kacSignedPrefixDifference, hz, clippedResidual]
          using hResidual
      · exact Or.inl hGaussian
    calc
      _ = R.real (F ⁻¹' signedPrefixFailure β u n) := map_measureReal_apply hF (measurableSet_signedPrefixFailure β u n)
      _ ≤ R.real ((Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' E)) := measureReal_mono_of_ae_subset hSub
      _ ≤ R.real (Prod.fst ⁻¹' A) + R.real (Prod.snd ⁻¹' E) := measureReal_union_le _ _
      _ ≤ μ.real A + (iidCoefficientMeasure ν).real E := add_le_add
        (measureReal_preimage_le_of_preserving hRFst A) (measureReal_preimage_le_of_preserving hRSnd E)
      _ ≤ ε / 2 + ε / 2 := add_le_add hNearN hResN
      _ = ε := by ring

end KacSecondMomentLimitSet
