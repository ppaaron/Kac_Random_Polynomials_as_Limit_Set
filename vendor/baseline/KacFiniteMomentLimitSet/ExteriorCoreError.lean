import KacFiniteMomentLimitSet.FiniteMomentExteriorUpper
import KacLimitSet2611.KacExteriorWindowAssembly

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem reversedSignedRootCount_core_le_exterior
    {ξ : ℕ → ℝ} {n j : ℕ} (hjn : j ≤ n) (hj : ξ j ≠ 0) {a r : ℝ} (ha : 0 < a) :
    reversedSignedRootCount ξ n (Icc (Real.tanh a) (Real.tanh r)) ≤
      (realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ) := by
  have h := kacReciprocalMainCount_le_exterior ξ n (b := r) ha
  rw [kacReciprocalMainCount_eq_signed_counts hjn hj ha] at h
  simp only [signedKacCoefficients_one_eq, signedKacCoefficients_neg_one_eq] at h
  dsimp only [reversedSignedRootCount]
  exact_mod_cast h

theorem sparseCoreLeft_positive (T q : ℝ) : 0 < sparseCoreLeft T q := by
  have h := Real.log_natCast_nonneg (sparseBlockScale T q)
  dsimp only [sparseCoreLeft]
  linarith only [h]

theorem finite_moment_exterior_core_error_one_event
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (q : ℝ → ℕ) (hOne : ∀ T, 1 ≤ q T) (hTop : Tendsto q atTop atTop) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      |(realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ) - reversedSignedRootCount ξ n
        (Icc (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))
          (Real.tanh (sparseCoreRight (dyadicLogScale b))))| ≤ ρ * dyadicLogScale b := by
  let s (b : ℕ) := sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)
  have hLeft := finite_moment_sublinear_tanh_one_event hp hM hMean hSecond
    kacBinaryPhase kacBinaryPhase_abs s (Filter.Eventually.of_forall (fun _ => sparseCoreLeft_nonneg _ _))
    ((sparseCoreLeft_div_tendsto_zero q hOne hTop).comp dyadicLogScale_tendsto)
  have hRight := finite_moment_right_transition_one_event hp hM hMean hSecond kacBinaryPhase kacBinaryPhase_abs
  have hEnd := finite_moment_reciprocal_legacy_endpoint_ae hp hp₁ hM hMean hSecond
  filter_upwards [hLeft, hRight, hEnd, ae_iidCoefficient_exists_ne_zero_of_secondMoment hSecond]
    with ξ hL hR hE hNZ
  obtain ⟨j, hj⟩ := hNZ
  intro ρ hρ
  have hThird : 0 < ρ / 3 := by positivity
  filter_upwards [hL (ρ / 3) hThird, hR (ρ / 3) hThird,
    dyadic_small_of_div_log_tendsto hE hThird,
    eventually_on_dyadic_blocks (eventually_ge_atTop j)] with b hL hR hE hDegrees
  intro n hn
  have hParts := exteriorRootCount_four_part_upper ξ n (s b) (sparseCoreRight (dyadicLogScale b))
    (gaussianFiniteCoreEndpoint n)
  rw [reversedSignedRootCount_endpoint] at hParts
  have hL' : reversedSignedRootCount ξ n (Icc 0 (Real.tanh (s b))) ≤ (ρ / 3) * dyadicLogScale b := by
    simpa only [sum_binary_reversed_root_counts] using hL n hn
  have hR' : reversedSignedRootCount ξ n
      (Icc (Real.tanh (sparseCoreRight (dyadicLogScale b))) (Real.tanh (gaussianFiniteCoreEndpoint n))) ≤
      (ρ / 3) * dyadicLogScale b := by simpa only [sum_binary_reversed_root_counts] using hR n hn
  have hEndN := hE n hn
  have hLower := reversedSignedRootCount_core_le_exterior (hDegrees n hn) hj
    (a := s b) (r := sparseCoreRight (dyadicLogScale b))
    (sparseCoreLeft_positive (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
  rw [abs_of_nonneg (sub_nonneg.mpr hLower)]
  dsimp only [s] at hParts hL'
  linarith only [hParts, hL', hR', hEndN]

end KacFiniteMomentLimitSet
