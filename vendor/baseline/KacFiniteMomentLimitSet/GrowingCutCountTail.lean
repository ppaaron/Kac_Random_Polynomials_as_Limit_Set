import KacFiniteMomentLimitSet.FiniteMomentGrowingCutRoots
import KacFiniteMomentLimitSet.ThresholdRowFamily
import KacFiniteMomentLimitSet.VariableCountJointTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem finite_moment_growing_cut_count_excess_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512,
      ∀ L : ℝ, L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (n k b C : ℕ) (t : Bool × ℕ → ℝ),
      b ≤ C → H ≤ (b : ℝ) → 4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (b : ℝ)) →
      (k : ℝ) * Real.log (Real.exp 1 + (C : ℝ)) ≤ ε * (b : ℝ) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, 8 ≤ ⌊(t s)⁻¹⌋₊) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        {ξ | C + S.card * b ≤ ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2}) ≤
          Real.exp (-(Λ / 2 * (C : ℝ))) * ((1 - Real.exp (-(Λ / 2)))⁻¹) ^ S.card := by
  classical
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ := finite_moment_growing_cut_joint_root_bound hp hM hMean0 hSecond1 α hα
  refine ⟨L₀, ε, hL₀, hε, ?_⟩
  intro Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, hRoot⟩ := hBackend Λ hΛ
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro L hL₀L S n k b C t hbC hLarge hCap hLoss ht htSmall hDyadic hHoles hCut
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k}
  let X (s : S) (ξ : ℕ → ℝ) := shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2
  have hTail (w : S → Fin (C + 1)) (hw : ∀ s, w s = 0 ∨ b ≤ (w s).val) :
      (iidCoefficientMeasure ν).real (G ∩ {ξ | ∀ s, (w s).val ≤ X s ξ}) ≤
        Real.exp (-(Λ * ∑ s, ((w s).val : ℝ))) := by
    let F := activeThresholdRows S w
    let h := positiveThresholdHeight S w
    have hFS : F ⊆ S := activeThresholdRows_subset S w
    have hBase (s : Bool × ℕ) (hs : s ∈ F) : (b : ℝ) ≤ (h s : ℝ) :=
      Nat.cast_le.mpr (positiveThresholdHeight_active_ge_baseline S w (fun _ => b) hw hs)
    have hUpper (s : Bool × ℕ) (hs : s ∈ F) : (h s : ℝ) ≤ (C : ℝ) :=
      Nat.cast_le.mpr (positiveThresholdHeight_active_le_cap S w hs)
    have hCap' (s : Bool × ℕ) (hs : s ∈ F) : 4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (h s : ℝ)) :=
      hCap.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBase s hs) (by norm_num)))
    have hLoss' (s : Bool × ℕ) (hs : s ∈ F) :
        (k : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ) := by
      have hLog := Real.log_le_log (by positivity : 0 < Real.exp 1 + (h s : ℝ))
        (by linarith only [hUpper s hs] : Real.exp 1 + (h s : ℝ) ≤ Real.exp 1 + (C : ℝ))
      exact (mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg k)).trans
        (hLoss.trans (mul_le_mul_of_nonneg_left (hBase s hs) hε.le))
    have hCut' (s : Bool × ℕ) (hs : s ∈ F) : ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n + 1 :=
      (Nat.ceil_mono (mul_le_mul_of_nonneg_left (hUpper s hs) (by positivity))).trans (hCut s (hFS hs))
    have hBound := hRoot L hL₀L F h n k t (n + 1) (positiveThresholdHeight_positive S w)
      (fun s hs => hLarge.trans (hBase s hs)) hCap' (fun s hs => ht s (hFS hs))
      (fun s hs => htSmall s (hFS hs)) (fun s hs => hDyadic s (hFS hs)) hLoss'
      (fun s hs => hHoles s (hFS hs)) hCut' (Nat.le_of_lt (n + 1).lt_two_pow_self)
    have hSub : G ∩ {ξ | ∀ s, (w s).val ≤ X s ξ} ⊆ G ∩
        ⋂ s ∈ F, {ξ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)} := by
      intro ξ hξ
      refine ⟨hξ.1, Set.mem_iInter.mpr (fun s => Set.mem_iInter.mpr (fun hs => ?_))⟩
      have hsS := hFS hs
      let r : S := ⟨s, hsS⟩
      have hEq : h s = (w r).val := by
        dsimp only [h]
        rw [positiveThresholdHeight_on_active S w hs]
        exact extendedThreshold_on_subtype S w r
      change 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)
      have hCount : (w r).val ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2 := hξ.2 r
      omega
    refine (measureReal_mono hSub).trans (hBound.trans_eq ?_)
    rw [sum_positiveThresholdHeight_active S w]
  have hBound := measureReal_variable_sum_count_tail_le (fun _ : S => b) (fun _ => hbC) X G hΛ hTail
  dsimp only [X, G] at hBound
  have hSum (ξ : ℕ → ℝ) : (∑ s : S, shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2) =
      ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2 :=
    Finset.sum_coe_sort S (fun s : Bool × ℕ => shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2)
  simp_rw [hSum] at hBound
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using hBound

end KacFiniteMomentLimitSet
