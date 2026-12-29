import KacSecondMomentLimitSet.SecondMomentConditionalRoots
import KacSecondMomentLimitSet.AmplitudeThresholdGoodData

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem second_moment_admissible_threshold_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ B ≥ 0, ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512,
      ∀ (S : Finset (Bool × ℕ)) (n C : ℕ) (t : Bool × ℕ → ℝ) (T : ℝ),
      4 * B + 18 ≤ T →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      ∀ w : S → Fin (C + 1), (∀ s : S, w s = 0 ∨ H ≤ ((w s).val : ℝ)) →
      (iidCoefficientMeasure ν).real {ξ |
        (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T ∧
        (∀ s : S, (w s).val ≤ shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2) ∧
        (∀ s : S, 0 < (w s).val → amplitudeFilterAdmissible L ε n (w s).val (t s) ξ)} ≤
          Real.exp (-(Λ * ∑ s : S, ((w s).val : ℝ))) := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := second_moment_joint_shallow_root_bound_on_good_data hM hMean0 hSecond1 α hα
  refine ⟨L, ε, hL, hε, ?_⟩
  intro B hB Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, hRoot⟩ := hBackend Λ hΛ
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro S n C t T hT ht htT hDyadic hScales hCut w hW
  let F := activeThresholdRows S w
  let h := positiveThresholdHeight S w
  have hFS : F ⊆ S := activeThresholdRows_subset S w
  have hCeilMin (r : S) : w r = 0 ∨ ⌈H⌉₊ ≤ (w r).val := by
    rcases hW r with hz | hLarge
    · exact Or.inl hz
    · exact Or.inr (Nat.ceil_le.mpr hLarge)
  have hLarge (s : Bool × ℕ) (hs : s ∈ F) : H ≤ (h s : ℝ) :=
    (Nat.le_ceil H).trans (Nat.cast_le.mpr
      (positiveThresholdHeight_active_ge_baseline S w (fun _ => ⌈H⌉₊) hCeilMin hs))
  have hCut' (s : Bool × ℕ) (hs : s ∈ F) : ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n + 1 := by
    refine (Nat.ceil_mono ?_).trans (hCut s (hFS hs))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (positiveThresholdHeight_active_le_cap S w hs)) (by positivity)
  have hCover : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt (n + 1).lt_two_pow_self
  have hBound := hRoot F h (fun _ => n) t (n + 1) (positiveThresholdHeight_positive S w) hLarge
    (fun s hs => ht s (hFS hs)) (fun s hs => htT s (hFS hs))
    (fun s hs => hDyadic s (hFS hs)) hCut' (fun _ _ => hCover)
  have hSub := amplitude_threshold_event_subset_good_data (ε := ε) (zero_lt_one.trans_le hL) hB hT S α n C t w
    ht hScales (fun s hs => (hDyadic s hs).2)
  refine (measureReal_mono hSub).trans (hBound.trans_eq ?_)
  rw [sum_positiveThresholdHeight_active S w]

end KacSecondMomentLimitSet
