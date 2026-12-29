import KacFiniteMomentLimitSet.SparseAnnulusUniformTail
import KacFiniteMomentLimitSet.RightTransitionDegree
import KacFiniteMomentLimitSet.RightBoundaryScales
import KacFiniteMomentLimitSet.BetweenDyadicAnnulusCover
import KacFiniteMomentLimitSet.DyadicUniformCountAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem right_transition_root_count_le_annuli
    (α : Bool → ℕ → ℝ) (ξ : ℕ → ℝ) (n : ℕ) {T : ℝ}
    (hLo : 1 ≤ sparseCoreRight T ∧
      4 * Real.exp (-2 * sparseCoreRight T) < 1 / (2 : ℝ) ^ rightTransitionLowerIndex T)
    (hHi : 1 ≤ gaussianFiniteCoreEndpoint n ∧
      1 / (2 : ℝ) ^ rightTransitionUpperIndex T ≤ Real.exp (-2 * gaussianFiniteCoreEndpoint n)) :
    (∑ σ : Bool, realRootCount (kacPolynomial (fun i => α σ i * ξ i) n)
      (Icc (Real.tanh (sparseCoreRight T)) (Real.tanh (gaussianFiniteCoreEndpoint n)))) ≤
      ∑ s ∈ rightTransitionRows T, dyadicShallowAnnulusCount α ξ n s := by
  classical
  rw [rightTransitionRows, Finset.sum_product]
  apply Finset.sum_le_sum
  intro σ _
  let P := kacPolynomial (fun i => α σ i * ξ i) n
  exact (realRootCount_mono P
    (tanh_window_subset_dyadic_annuli_between hLo.1 hHi.1 hHi.2 hLo.2)).trans
      (realRootCount_union_finset_le_sum P _ _)

set_option maxHeartbeats 2000000 in
theorem finite_moment_right_transition_one_event
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc (Real.tanh (sparseCoreRight (dyadicLogScale b)))
          (Real.tanh (gaussianFiniteCoreEndpoint n))) : ℝ)) ≤ ρ * dyadicLogScale b := by
  have hAnnuli : ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ s ∈ rightTransitionRows (dyadicLogScale b),
        (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) ≤
          ρ * dyadicLogScale b := by
    apply dyadic_uniform_count_one_event
      (fun ξ n T => ∑ s ∈ rightTransitionRows T, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ))
    intro ρ hρ
    obtain ⟨K, _hK, hTail⟩ := finite_moment_sparse_annulus_uniform_tail hp hM hMean hSecond α hα
      rightTransitionRows rightTransitionRows_baseline_sublinear (fun _ ht => eventually_rightTransitionRows_scale ht)
      (fun _ hρ => eventually_rightTransition_degree_cut hρ) hρ (by norm_num : (0 : ℝ) < 2)
    apply dyadic_uniform_count_ae_of_tail
      (fun ξ n T => ∑ s ∈ rightTransitionRows T, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) (K := K)
    filter_upwards [hTail] with T hT
    intro n hn
    let B : Set (ℕ → ℝ) := {ξ | ρ * T ≤ ∑ s ∈ rightTransitionRows T, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
    exact (measureReal_preimage_le_of_preserving (measurePreserving_reverseCoefficientPrefix ν n) B).trans (hT n hn)
  filter_upwards [hAnnuli] with ξ hξ
  intro ρ hρ
  filter_upwards [hξ ρ hρ, dyadicLogScale_tendsto.eventually eventually_rightTransition_lower_geometry,
    dyadicLogScale_tendsto.eventually eventually_rightTransition_upper_geometry] with b hb hLo hHi
  intro n hn
  have hNLo : Real.exp (dyadicLogScale b) ≤ (n : ℝ) := by
    rw [dyadicLogScale_exp]
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hNHi : (n : ℝ) ≤ 2 * Real.exp (dyadicLogScale b) := by
    rw [dyadicLogScale_exp]
    exact_mod_cast (Finset.mem_Ico.mp hn).2.le
  have hCount := right_transition_root_count_le_annuli α (reverseCoefficientPrefix n ξ) n hLo (hHi n hNLo hNHi)
  have hReal : (∑ σ : Bool, (realRootCount
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
      (Icc (Real.tanh (sparseCoreRight (dyadicLogScale b)))
        (Real.tanh (gaussianFiniteCoreEndpoint n))) : ℝ)) ≤
      ∑ s ∈ rightTransitionRows (dyadicLogScale b),
        (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ) := by exact_mod_cast hCount
  exact hReal.trans (hb n hn)

end KacFiniteMomentLimitSet
