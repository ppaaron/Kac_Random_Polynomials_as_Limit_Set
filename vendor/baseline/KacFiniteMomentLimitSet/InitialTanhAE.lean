import KacFiniteMomentLimitSet.InitialAnnulusTail
import KacFiniteMomentLimitSet.InitialTanhCover
import KacFiniteMomentLimitSet.InitialCompactAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2400000 in
theorem finite_moment_initial_tanh_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∀ ρ > 0, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc 0 (Real.tanh (3 * Real.log (dyadicLogScale b)))) : ℝ)) ≤
        ρ * dyadicLogScale b := by
  classical
  intro ρ hρ
  obtain ⟨u₀, K, _hK, hTail⟩ := finite_moment_initial_annulus_count_tail hp hM hMean0 hSecond1
    α hα (half_pos hρ) (by norm_num : (0 : ℝ) < 2)
  have hAnnuli : ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ s ∈ initialWindowRows u₀ (dyadicLogScale b),
        (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) ≤
          (ρ / 2) * dyadicLogScale b := by
    apply dyadic_uniform_count_ae_of_tail (fun ξ n T =>
      ∑ s ∈ initialWindowRows u₀ T, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) (K := K)
    filter_upwards [hTail] with T hT
    intro n hn
    let B : Set (ℕ → ℝ) := {ξ | (ρ / 2) * T ≤
      ∑ s ∈ initialWindowRows u₀ T, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
    exact (measureReal_preimage_le_of_preserving (measurePreserving_reverseCoefficientPrefix ν n) B).trans
      (hT n hn)
  obtain ⟨hc, hr, hrR⟩ := initial_compact_radius_geometry u₀
  have hCompact := finite_moment_initial_compact_ae hp hM hMean0 hSecond1 α hα hc hr hrR
  filter_upwards [hAnnuli, hCompact] with ξ hAnnuli hCompact
  filter_upwards [hAnnuli, hCompact (ρ / 2) (half_pos hρ),
    dyadicLogScale_tendsto.eventually eventually_tanh_middle_start_geometry] with b hb hC hT
  intro n hn
  have hNat := initial_tanh_root_count_le_compact_annuli α (reverseCoefficientPrefix n ξ) n u₀ hT.1
  have hReal : (∑ σ : Bool, (realRootCount
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
      (Icc 0 (Real.tanh (3 * Real.log (dyadicLogScale b)))) : ℝ)) ≤
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc 0 (Real.exp (-(1 / (2 : ℝ) ^ u₀)))) : ℝ)) +
      ∑ s ∈ initialWindowRows u₀ (dyadicLogScale b),
        (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ) := by
    exact_mod_cast hNat
  exact hReal.trans ((add_le_add (hC n hn) (hb n hn)).trans_eq (by ring))

theorem finite_moment_initial_tanh_one_event
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc 0 (Real.tanh (3 * Real.log (dyadicLogScale b)))) : ℝ)) ≤
        ρ * dyadicLogScale b := by
  exact dyadic_uniform_count_one_event (fun ξ n T =>
    ∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
      (Icc 0 (Real.tanh (3 * Real.log T))) : ℝ))
    (finite_moment_initial_tanh_ae hp hM hMean0 hSecond1 α hα)

end KacFiniteMomentLimitSet
