import KacFiniteMomentLimitSet.UniformCenteredCappedArrays
import KacFiniteMomentLimitSet.UniformFrozenEliminatedRoots
import KacFiniteMomentLimitSet.FrozenShallowData
import KacFiniteMomentLimitSet.CappedWitnessSections
import KacFiniteMomentLimitSet.CappedMeanSubsetBudget
import KacFiniteMomentLimitSet.FilteredCommonParameters

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem finite_moment_growing_cut_joint_root_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512,
      ∀ (L : ℝ), L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (h : Bool × ℕ → ℕ)
      (n k : ℕ) (t : Bool × ℕ → ℝ) (N : ℕ),
      (∀ s, 1 ≤ h s) → (∀ s ∈ S, H ≤ (h s : ℝ)) →
      (∀ s ∈ S, 4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (h s : ℝ))) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, (k : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ)) →
      (∀ s ∈ S, 8 ≤ ⌊(t s)⁻¹⌋₊) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n + 1) → n + 1 ≤ 2 ^ N →
      (iidCoefficientMeasure ν).real
        ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        ⋂ s ∈ S, {ξ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)}) ≤
          Real.exp (-(Λ * ∑ s ∈ S, (h s : ℝ))) := by
  classical
  obtain ⟨L₀, r, ρ, hL₀, hr, hρ, hρOne, hArrays⟩ := uniform_centered_capped_arrays hp hM hMean0 hSecond1
  obtain ⟨η, ε, hη, _, hSmall, hε, hεη, hGap, hBase, hExponent, hKernelLoss⟩ :=
    exists_filtered_common_parameters (a₁ := 1 / 8) (b := 1 / 4) (ηmax := 1)
      (γ := 1 / 1024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨L₀, ε, hL₀, hε, ?_⟩
  intro Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, hFrozen⟩ := uniform_frozen_eliminated_root_witness_bound (Ω := ℕ → ℝ)
    hr hρ hρOne.le hη hε hεη hGap hSmall hBase hExponent hKernelLoss (M := 2) (by norm_num) hΛ
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro L hL₀L S h n k t N hh hLarge hCap ht htSmall hDyadic hLoss hHoles hCut hCover
  have hL : 1 ≤ L := hL₀.trans hL₀L
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hMass, hP, hXm, hInd, hBound, hCentMean, hCentSecond, hGapLaw, hMeanBudget⟩ := hArrays L hL₀L
  letI := hP
  let X := centeredCappedCoordinate ν L
  let m (i : ℕ) := truncationMean ν (outlierThreshold L i)
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k}
  have hG : MeasurableSet G := measurableSet_le (measurable_finiteOutlierIndices_card (outlierThreshold L) n) measurable_const
  have hInvariant : ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      cappedFilledRow (outlierThreshold L) z ∈ G ↔ z.1 ∈ G := by
    simpa only [G] using capped_fill_outlier_predicate_invariant L hMass n (fun J _ => J.card ≤ k)
  apply capped_fill_joint_root_probability_le_of_witness_sections (outlierThreshold L) hMass S α (fun _ => n) h t
    (fun s _ => by have hhs := hh s; omega) m G hG hInvariant (Real.exp_pos _).le
  intro a ha
  let J := finiteOutlierIndices (outlierThreshold L) n a
  have hJD : J ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
  have hJcard : J.card ≤ k := ha
  have hFilter (s : Bool × ℕ) (hs : s ∈ S) :
      (J.card : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ) := by
    have hLog : 0 ≤ Real.log (Real.exp 1 + (h s : ℝ)) := Real.log_nonneg
      (by linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1), Nat.cast_nonneg (α := ℝ) (h s)])
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJcard) hLog).trans (hLoss s hs)
  have hMeans : (∑ i ∈ Finset.range (n + 1) \ J, m i ^ 2) ≤ (2 : ℝ) ^ 2 := by
    have hBudget := capped_mean_square_budget_on_subset ν L (n + 1) (hMeanBudget (n + 1))
      (Finset.range (n + 1) \ J) Finset.sdiff_subset
    have hRatio : 2 / L ≤ (2 : ℝ) := (div_le_iff₀ hLpos).mpr (by linarith only [hL])
    exact hBudget.trans (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / L) hRatio 2)
  have hProb := hFrozen (cappedArrayMeasure ν L) X hXm hInd (show 0 ≤ 2 * L by positivity)
    hBound hCentMean hCentSecond α hα hGapLaw S h (fun _ => n) t (fun _ => J) (fun _ => J)
    (fun _ => a) (fun _ => m) N hh hLarge
    (fun s hs => by have hC := hCap s hs; linarith only [hC]) ht htSmall hDyadic hFilter hHoles
    (fun _ _ => Finset.Subset.refl _) (fun _ _ => hJD) hCut (fun _ _ => hCover) (fun _ _ => hMeans)
  simpa only [cappedArrayMeasure, X, centeredCappedCoordinate, m, J] using hProb

end KacFiniteMomentLimitSet
