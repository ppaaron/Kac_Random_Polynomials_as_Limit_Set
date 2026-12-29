import KacFiniteMomentLimitSet.FiniteMomentFrequentTransfer
import KacFiniteMomentLimitSet.SelectedSubsequenceLimits

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem frequently_degrees_of_exterior_hits
    (ξ : ℕ → ℝ) (A : Set ℕ) (c δ : ℝ)
    (hBlocks : ∃ᶠ b : ℕ in atTop, ξ ∈ originalExteriorHitSet A c δ b) :
    ∃ᶠ n : ℕ in atTop, n ∈ A ∧ |normalizedRootCount ξ {x | 1 < |x|} n - c| < δ := by
  have hPow : Tendsto (fun b : ℕ => 2 ^ b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨b, hb, hN⟩ := (hBlocks.and_eventually (hPow.eventually (eventually_ge_atTop N))).exists
  obtain ⟨n, hn, hA, hNear⟩ := hb
  exact ⟨n, hN.trans (Finset.mem_Ico.mp hn).1, hA, hNear⟩

theorem finite_power_gaussian_selected_degree_transfer
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    GaussianSelectedDegreeTransfer ν := by
  intro A c hGaussian
  have hAll := ae_all_iff.mpr (fun k : ℕ => finite_moment_transfer_frequent_neighborhood
    hp hp₁ hM hMean hSecond A c hGaussian (δ := 1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [hAll] with ξ hξ
  apply subsequence_limit_along_of_frequently_near
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hNear := frequently_degrees_of_exterior_hits ξ A c (1 / ((k : ℝ) + 1)) (hξ k)
  exact hNear.mono (fun n hn => ⟨hn.1, hn.2.trans hk⟩)

theorem finite_moment_gaussian_selected_degree_transfer
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) (hM : HasFinitePowerMoment ν) : GaussianSelectedDegreeTransfer ν := by
  obtain ⟨p, hp, hp₁, hMoment⟩ := exists_exponent_between_two_and_three hM
  exact finite_power_gaussian_selected_degree_transfer hp hp₁ hMoment hStd.1 hStd.2

end KacFiniteMomentLimitSet
