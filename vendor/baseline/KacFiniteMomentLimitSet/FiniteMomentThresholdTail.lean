import KacFiniteMomentLimitSet.FiniteMomentConditionalRoots
import KacFiniteMomentLimitSet.ThresholdGoodData
import KacFiniteMomentLimitSet.DyadicBaselineScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2600000 in
theorem finite_moment_admissible_threshold_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ B ≥ 0, ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512, ∃ A > 0,
      ∀ (S : Finset (Bool × ℕ)) (n C : ℕ) (t : Bool × ℕ → ℝ) (T : ℝ),
      4 * B + 18 ≤ T → (∀ s ∈ S, 1 ≤ s.2) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      ∀ w : S → Fin (C + 1),
      (∀ s : S, w s = 0 ∨ dyadicShallowBaseline (H + A * Real.log 2) A T s.val.2 ≤ (w s).val) →
      (iidCoefficientMeasure ν).real {ξ |
        (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T ∧
        (∀ s : S, (w s).val ≤ shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2) ∧
        (∀ s : S, 0 < (w s).val → shallowFilterAdmissible L ε n (w s).val (t s) ξ)} ≤
          Real.exp (-(Λ * ∑ s : S, ((w s).val : ℝ))) := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := finite_moment_joint_shallow_root_bound_on_good_data hp hM hMean0 hSecond1 α hα
  refine ⟨L, ε, hL, hε, ?_⟩
  intro B hB Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, A, hA, hRoot⟩ := hBackend B hB Λ hΛ
  refine ⟨T₀, hT₀, H, hH, A, hA, ?_⟩
  intro S n C t T hT hu ht htT hDyadic hScales hCut w hW
  have hTnonneg : 0 ≤ T := by linarith only [hT, hB]
  let F := activeThresholdRows S w
  let h := positiveThresholdHeight S w
  have hFS : F ⊆ S := activeThresholdRows_subset S w
  have hBase (s : Bool × ℕ) (hs : s ∈ F) :
      (dyadicShallowBaseline (H + A * Real.log 2) A T s.2 : ℝ) ≤ (h s : ℝ) :=
    Nat.cast_le.mpr (positiveThresholdHeight_active_ge_baseline S w
      (fun s => dyadicShallowBaseline (H + A * Real.log 2) A T s.2) hW hs)
  have hLarge (s : Bool × ℕ) (hs : s ∈ F) : H ≤ (h s : ℝ) := by
    have hBaseline := dyadicShallowBaseline_ge_height (H := H + A * Real.log 2) hA.le hTnonneg s.2
    have hLog : 0 ≤ A * Real.log 2 := mul_nonneg hA.le (Real.log_nonneg (by norm_num))
    linarith only [hBaseline, hBase s hs, hLog]
  have hCut' (s : Bool × ℕ) (hs : s ∈ F) : ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n + 1 := by
    refine (Nat.ceil_mono ?_).trans (hCut s (hFS hs))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (positiveThresholdHeight_active_le_cap S w hs)) (by positivity)
  have hCover : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt (n + 1).lt_two_pow_self
  have hScale (s : Bool × ℕ) (hs : s ∈ F) :
      A * Real.log (Real.exp 1 + T / (1 + Real.log ((h s : ℝ) / t s))) ≤ (h s : ℝ) := by
    apply dyadic_baseline_dominates_height_scale (by linarith only [hH]) hA.le hTnonneg
      (ht s (hFS hs)) (by exact_mod_cast positiveThresholdHeight_positive S w s)
      (hu s (hFS hs)) (hDyadic s (hFS hs)).2 (hBase s hs)
  have hBound := hRoot F h (fun _ => n) t (n + 1) T hTnonneg (positiveThresholdHeight_positive S w)
    hLarge (fun s hs => ht s (hFS hs)) (fun s hs => htT s (hFS hs))
    (fun s hs => hDyadic s (hFS hs)) hCut' (fun _ _ => hCover) hScale
  have hSub := threshold_admissible_event_subset_good_data (ε := ε) (zero_lt_one.trans_le hL) hB hT S α n C t w ht hScales
    (fun s hs => (hDyadic s hs).2)
  refine (measureReal_mono hSub).trans (hBound.trans_eq ?_)
  rw [sum_positiveThresholdHeight_active S w]

end KacFiniteMomentLimitSet
