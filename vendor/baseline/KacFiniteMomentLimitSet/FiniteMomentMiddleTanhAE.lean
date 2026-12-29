import KacFiniteMomentLimitSet.FiniteMomentMiddleShallowAE
import KacFiniteMomentLimitSet.ShallowTanhGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2200000 in
theorem finite_moment_sublinear_middle_tanh_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (s : ℕ → ℝ) (hs : ∀ᶠ b : ℕ in atTop, 0 ≤ s b)
    (hRatio : Tendsto (fun b => s b / dyadicLogScale b) atTop (𝓝 0)) :
    ∀ ρ > 0, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc (Real.tanh (3 * Real.log (dyadicLogScale b))) (Real.tanh (s b))) : ℝ)) ≤
        ρ * dyadicLogScale b := by
  classical
  let R (b : ℕ) := shallowUpperDyadicIndex (s b)
  let S (b : ℕ) := middleShallowRows (dyadicLogScale b) (R b)
  have hR : Tendsto (fun b => ((R b + 1 : ℕ) : ℝ) / dyadicLogScale b) atTop (𝓝 0) :=
    shallowUpperDyadicIndex_sublinear dyadicLogScale s dyadicLogScale_tendsto hs hRatio
  have hTail := finite_moment_sublinear_large_scale_annuli_ae hp hM hMean0 hSecond1 α hα
    (fun b => R b + 1) S hR (fun b => middleShallowRows_subset _ _)
    (Filter.Eventually.of_forall (fun _ _ hs => middleShallowRows_scale hs))
  intro ρ hρ
  filter_upwards [hTail ρ hρ] with ξ hξ
  filter_upwards [hξ,
    dyadicLogScale_tendsto.eventually eventually_tanh_middle_start_geometry,
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with b hb hStart hT
  intro n hn
  have hCover := tanh_window_subset_shallow_log_window hStart.1 hStart.2
    (shallowUpperDyadicIndex_log_lower (s b))
  have hNat : (∑ σ : Bool, realRootCount
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
      (Icc (Real.tanh (3 * Real.log (dyadicLogScale b))) (Real.tanh (s b)))) ≤
      ∑ r ∈ S b, dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n r := by
    refine (Finset.sum_le_sum (fun σ _ => realRootCount_mono
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n) hCover)).trans ?_
    exact signed_root_count_shallow_log_window_le_annuli α (reverseCoefficientPrefix n ξ) n hT (R b)
  have hReal : (∑ σ : Bool, (realRootCount
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
      (Icc (Real.tanh (3 * Real.log (dyadicLogScale b))) (Real.tanh (s b))) : ℝ)) ≤
      ∑ r ∈ S b, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n r : ℝ) := by
    exact_mod_cast hNat
  exact hReal.trans (hb n hn)

theorem finite_moment_sublinear_middle_tanh_one_event
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (s : ℕ → ℝ) (hs : ∀ᶠ b : ℕ in atTop, 0 ≤ s b)
    (hRatio : Tendsto (fun b => s b / dyadicLogScale b) atTop (𝓝 0)) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc (Real.tanh (3 * Real.log (dyadicLogScale b))) (Real.tanh (s b))) : ℝ)) ≤
        ρ * dyadicLogScale b := by
  have h := ae_all_iff.mpr (fun k : ℕ => finite_moment_sublinear_middle_tanh_ae hp hM hMean0 hSecond1 α hα
    s hs hRatio (1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [h] with ξ hξ
  intro ρ hρ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  filter_upwards [hξ k, dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with b hb hT
  intro n hn
  exact (hb n hn).trans (mul_le_mul_of_nonneg_right hk.le hT)

end KacFiniteMomentLimitSet
