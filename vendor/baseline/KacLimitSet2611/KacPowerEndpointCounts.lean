import KacLimitSet2611.KacEndpointPowerCoupling
import KacLimitSet2611.KacIntervalParity

/-! A polynomial saving on all intervals gives negligible counts at both
forward and reciprocal endpoints. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem ae_kacEndpointCounts_div_log_tendsto_zero_of_power_intervals
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    {C η : ℝ} (hη : 0<η)
    (herror : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, a≤b → b≤N → ∀ σ : ℝ, |σ|=1 →
      |kacSignedIntervalDifference (ξ ω) (gaussianForwardCoefficients (g ω)) σ a b| ≤ C*(N:ℝ)^(1/2-η)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (kacEndpointRootCount n (ξ ω):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (kacEndpointRootCount n (reverseKacCoefficients n (ξ ω)):ℝ)/Real.log (n:ℝ))
        atTop (𝓝 0) := by
  let F := gaussianForwardCoefficients ∘ g
  let B (n : ℕ) (ω : Ω) := gaussianBackwardCoefficients (n:ℤ) (g ω)
  have hF : MeasurePreserving F μ gaussianCoefficientMeasure := gaussianForwardCoefficients_preserving.comp hg
  have hB (n : ℕ) : MeasurePreserving (B n) μ gaussianCoefficientMeasure :=
    (show MeasurePreserving (gaussianBackwardCoefficients (n:ℤ)) gaussianBilateralMeasure gaussianCoefficientMeasure
      from ⟨measurable_gaussianBackwardCoefficients _,gaussianBackwardCoefficients_map _⟩).comp hg
  have h₁ := ae_kacEndpointRootCount_div_log_tendsto_zero_of_signed_power_prefix
    (fun _ => ξ) (fun _ => F) (fun _ => hF) (C:=C) hη
  have h₂ := ae_kacEndpointRootCount_div_log_tendsto_zero_of_signed_power_prefix
    (fun n ω => reverseKacCoefficients n (ξ ω)) B hB (C:=C) hη
  have hFErr : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j≤n+1, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference (ξ ω) (F ω) σ j|≤C*((n:ℝ)+1)^(1/2-η) := by
    filter_upwards [herror] with ω hω
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with n hn j hj σ hσ
    have he := hn 0 j (Nat.zero_le _) hj σ hσ
    simpa only [F,Function.comp_apply,kacSignedIntervalDifference,Nat.Ico_zero_eq_range,
      kacSignedPrefixDifference,Nat.cast_add,Nat.cast_one] using he
  have hBErr : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j≤n+1, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference (reverseKacCoefficients n (ξ ω)) (B n ω) σ j|≤C*((n:ℝ)+1)^(1/2-η) := by
    filter_upwards [herror] with ω hω
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with n hn j hj σ hσ
    have he : kacSignedPrefixDifference (reverseKacCoefficients n (ξ ω)) (B n ω) σ j =
        kacSignedPrefixDifference (reverseKacCoefficients n (ξ ω)) (reverseKacCoefficients n (F ω)) σ j := by
      unfold kacSignedPrefixDifference
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Nat.le_of_lt_succ ((Finset.mem_range.mp hi).trans_le hj)
      simp only [F,B,Function.comp_apply,gaussianBackwardCoefficients,reverseKacCoefficients,
        gaussianForwardCoefficients,Nat.cast_sub hi']
    rw [he,abs_kacSignedPrefixDifference_reverse_eq_interval _ _ hσ hj]
    simpa only [F,Function.comp_apply,Nat.cast_add,Nat.cast_one] using
      hn (n+1-j) (n+1) (Nat.sub_le _ _) le_rfl σ hσ
  filter_upwards [h₁ hFErr,h₂ hBErr] with ω hf hb
  exact ⟨hf,hb⟩

end KacLimitSet2611

