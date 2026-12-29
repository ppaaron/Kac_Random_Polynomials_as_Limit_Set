import KacFiniteMomentLimitSet.CenteredCappedArray
import KacFiniteMomentLimitSet.FrozenOutlierJointRoots
import KacFiniteMomentLimitSet.FrozenShallowData
import KacFiniteMomentLimitSet.CappedWitnessSections
import KacFiniteMomentLimitSet.CappedMeanSubsetBudget
import KacFiniteMomentLimitSet.FilteredCommonParameters

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem finite_moment_joint_shallow_root_bound_on_good_data
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ W ≥ 0, ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512, ∃ A > 0,
      ∀ (S : Finset (Bool × ℕ)) (h n : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) (N : ℕ) (T : ℝ),
      0 ≤ T → (∀ s, 1 ≤ h s) → (∀ s ∈ S, H ≤ (h s : ℝ)) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n s + 1) →
      (∀ s ∈ S, n s + 1 ≤ 2 ^ N) →
      (∀ s ∈ S, A * Real.log (Real.exp 1 + T / (1 + Real.log ((h s : ℝ) / t s))) ≤ (h s : ℝ)) →
      (iidCoefficientMeasure ν).real (frozenShallowGoodSet L W T ε S n h t ∩
        ⋂ s ∈ S, {ξ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) (n s) (t s)}) ≤
          Real.exp (-(Λ * ∑ s ∈ S, (h s : ℝ))) := by
  classical
  obtain ⟨L, r, ρ, hL, hr, hρ, hρOne, hMass, hP, hXm, hInd, hBound, hCentMean, hCentSecond, hGapLaw, hMeanBudget⟩ :=
    exists_centered_capped_array hp hM hMean0 hSecond1
  letI := hP
  let X := centeredCappedCoordinate ν L
  let m (i : ℕ) := truncationMean ν (outlierThreshold L i)
  obtain ⟨η, ε, hη, _, hSmall, hε, hεη, hGap, hBase, hExponent, hKernelLoss⟩ :=
    exists_filtered_common_parameters (a₁ := 1 / 8) (b := 1 / 4) (ηmax := 1)
      (γ := 1 / 1024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨L, ε, hL, hε, ?_⟩
  intro W hW Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, A, hA, hFrozen⟩ := frozen_outlier_joint_root_witness_bound X hXm hInd
    (show 0 ≤ 2 * L by linarith only [hL]) hBound hCentMean hCentSecond α hα hr hρ hρOne.le hGapLaw
    hη hε hεη hGap hSmall hBase hExponent hKernelLoss
    (Lcut := L) (W := W) (M := 2 / L) (zero_lt_one.trans_le hL) hW (by positivity) hΛ
  refine ⟨T₀, hT₀, H, hH, A, hA, ?_⟩
  intro S h n t N T hT hh hLarge ht htSmall hDyadic hCut hCover hScale
  apply capped_fill_joint_root_probability_le_of_witness_sections (outlierThreshold L) hMass S α n h t
    (fun s _ => by have hhs := hh s; omega) m (frozenShallowGoodSet L W T ε S n h t)
    (frozenShallowGoodSet_measurable L W T ε S n h t)
    (frozenShallowGoodSet_filling_invariant L W T ε hMass S n h t) (Real.exp_pos _).le
  intro a ha
  let J (s : Bool × ℕ) := finiteOutlierIndices (outlierThreshold L) (n s) a
  let E (s : Bool × ℕ) := shallowDataFilter L (n s) (h s) (t s) a
  have hGood (s : Bool × ℕ) (hs : s ∈ S) := Set.mem_iInter.mp (Set.mem_iInter.mp ha s) hs
  have hJD (s : Bool × ℕ) (_ : s ∈ S) : J s ⊆ Finset.range (n s + 1) := Finset.filter_subset _ _
  have hOut (s : Bool × ℕ) (_ : s ∈ S) (i : ℕ) (hi : i ∈ J s) : outlierThreshold L i < |a i| :=
    (Finset.mem_filter.mp hi).2
  have hMeans (s : Bool × ℕ) (_ : s ∈ S) :
      (∑ i ∈ Finset.range (n s + 1) \ J s, m i ^ 2) ≤ (2 / L) ^ 2 :=
    capped_mean_square_budget_on_subset ν L (n s + 1) (hMeanBudget (n s + 1)) _ Finset.sdiff_subset
  have hProb := hFrozen S h n t E J (fun _ => a) (fun _ => m) N T hT hh hLarge ht htSmall hDyadic
    (fun s hs => (hGood s hs).2.2) (fun s hs => (hGood s hs).2.1) hJD hCut hCover hOut
    (fun s hs => (hGood s hs).1) hMeans (fun _ _ => rfl) hScale
  simpa only [cappedArrayMeasure, X, centeredCappedCoordinate, m, J] using hProb

end KacFiniteMomentLimitSet
