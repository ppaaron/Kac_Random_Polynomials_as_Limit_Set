import KacLimitSet2611.KacWeakSignedCoupling
import KacLimitSet2611.KacEndpointPowerCoupling
import KacLimitSet2611.KacIntervalParity
import KacLimitSet2611.KacPrefixReversal
import KacLimitSet2611.MeasurableKacRootCounts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem eventually_signed_power_prefix_uniform {η C : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n + 1,
      C * ((j : ℝ) + 1) ^ (1 / 2 - η) ≤ ((n : ℝ) + 1) ^ (1 / 2 - η / 2) := by
  let a := 1 / 2 - η
  have ha : 0 ≤ a := sub_nonneg.mpr hη₁
  have ha₁ : a ≤ 1 := by dsimp only [a]; linarith only [hη]
  have hTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [((tendsto_rpow_atTop (half_pos hη)).comp hTop).eventually
    (eventually_ge_atTop (2 * C))] with n hn j hj
  let x := (n : ℝ) + 1
  have hx : 0 < x := by dsimp only [x]; positivity
  have hN : (j : ℝ) + 1 ≤ 2 * x := by
    have h := Nat.cast_le (α := ℝ).mpr hj
    push_cast at h
    dsimp only [x]
    linarith only [h, Nat.cast_nonneg (α := ℝ) n]
  have hPow : ((j : ℝ) + 1) ^ a ≤ 2 * x ^ a := by
    refine (Real.rpow_le_rpow (by positivity) hN ha).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
    have hTwo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha₁
    rw [Real.rpow_one] at hTwo
    exact mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ C * (2 * x ^ a) := mul_le_mul_of_nonneg_left hPow hC.le
    _ = (2 * C) * x ^ a := by ring
    _ ≤ x ^ (η / 2) * x ^ a := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; dsimp only [a]; ring

theorem ae_reciprocal_endpoint_negligible_of_signed_power_coupling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X G : Ω → ℕ → ℝ) (hG : MeasurePreserving G P gaussianCoefficientMeasure)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hApprox : ∀ᵐ ω ∂P, ∃ C > (0 : ℝ), ∀ j : ℕ, ∀ σ : ℝ, |σ| = 1 →
      |kacSignedPrefixDifference (X ω) (G ω) σ j| ≤ C * ((j : ℝ) + 1) ^ (1 / 2 - η)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (kacEndpointRootCount n (reverseKacCoefficients n (X ω)) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
  let B (n : ℕ) := reverseCoefficientPrefix n ∘ G
  have hB (n : ℕ) : MeasurePreserving (B n) P gaussianCoefficientMeasure := by
    have h := measurePreserving_reverseCoefficientPrefix (gaussianReal 0 1) n
    rw [iidCoefficientMeasure_gaussian] at h
    exact h.comp hG
  apply ae_kacEndpointRootCount_div_log_tendsto_zero_of_signed_power_prefix
    (fun n ω => reverseKacCoefficients n (X ω)) B hB (C := 2) (half_pos hη)
  filter_upwards [hApprox] with ω hω
  obtain ⟨C, hC, hBound⟩ := hω
  filter_upwards [eventually_signed_power_prefix_uniform hη hη₁ hC] with n hn j hj σ hσ
  have hEq : kacSignedPrefixDifference (reverseKacCoefficients n (X ω)) (B n ω) σ j =
      kacSignedPrefixDifference (reverseKacCoefficients n (X ω)) (reverseKacCoefficients n (G ω)) σ j := by
    unfold kacSignedPrefixDifference
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i ≤ n := by have h := Finset.mem_range.mp hi; omega
    change σ ^ i * (X ω (n - i) - G ω (if i ≤ n then n - i else i)) =
      σ ^ i * (X ω (n - i) - G ω (n - i))
    rw [if_pos hiN]
  rw [hEq, abs_kacSignedPrefixDifference_reverse_eq_interval _ _ hσ hj,
    kacSignedIntervalDifference_eq_prefix_sub _ _ _ (Nat.sub_le _ _)]
  have hFirst := (hBound (n + 1) σ hσ).trans (hn (n + 1) le_rfl)
  have hSecond := (hBound (n + 1 - j) σ hσ).trans (hn (n + 1 - j) (Nat.sub_le _ _))
  exact (abs_sub _ _).trans (by linarith only [hFirst, hSecond])

theorem measurable_reciprocal_endpoint_normalized (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ =>
      (kacEndpointRootCount n (reverseKacCoefficients n ξ) : ℝ) / Real.log (n : ℝ)) := by
  have hRev : Measurable (fun ξ : ℕ → ℝ => reverseKacCoefficients n ξ) := by
    exact measurable_pi_lambda _ (fun i => measurable_pi_apply (n - i))
  have hAlt : Measurable (fun ξ : ℕ → ℝ =>
      alternatingKacCoefficients (reverseKacCoefficients n ξ)) := by
    exact measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply (n - i)))
  have hCount : Measurable (fun ξ : ℕ → ℝ => (realRootCount (kacPolynomial ξ n)
      (Icc (Real.tanh (gaussianFiniteCoreEndpoint n)) 1) : ℝ)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
      (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)
  simpa only [kacEndpointRootCount, kacPositiveEndpointRootCount, Nat.cast_add] using
    ((hCount.comp hRev).add (hCount.comp hAlt)).div_const (Real.log (n : ℝ))

theorem finite_moment_reciprocal_legacy_endpoint_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, Tendsto (fun n : ℕ =>
      (kacEndpointRootCount n (reverseKacCoefficients n ξ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hMoment : Integrable (fun x : ℝ => |x| ^ (2 + (p - 2))) ν := by
    simpa only [show 2 + (p - 2) = p by ring] using hM
  obtain ⟨ρ, η, hη, hη₁, P, hP, X, G, hX, hG, hApprox⟩ :=
    exists_kacSignedPowerPrefixCoupling_of_fractional_moment
      (by linarith only [hp] : 0 < p - 2) (by linarith only [hp₁] : p - 2 ≤ 1)
      hMoment hMean hSecond
  letI : IsProbabilityMeasure P := hP
  have hEndpoint := ae_reciprocal_endpoint_negligible_of_signed_power_coupling X G hG hη hη₁ hApprox
  have hSet : MeasurableSet {ξ : ℕ → ℝ | Tendsto (fun n : ℕ =>
      (kacEndpointRootCount n (reverseKacCoefficients n ξ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)} :=
    measurableSet_tendsto_fun measurable_reciprocal_endpoint_normalized measurable_const
  have hPush := (ae_map_iff hX.measurable.aemeasurable hSet).mpr hEndpoint
  rwa [hX.map_eq] at hPush

end KacFiniteMomentLimitSet
