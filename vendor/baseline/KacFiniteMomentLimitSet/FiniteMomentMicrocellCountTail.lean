import KacFiniteMomentLimitSet.FiniteMomentThresholdTail
import KacFiniteMomentLimitSet.ActualThresholdBadMass
import KacFiniteMomentLimitSet.AdmissibleCountJointTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611
open scoped Topology BigOperators

attribute [local instance] Classical.propDecidable

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem finite_moment_microcell_count_excess_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ B ≥ 0, ∀ κ > 0, ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512, ∃ A > 0,
      ∀ (S : Finset (Bool × ℕ)) (n C : ℕ) (c T : ℝ),
      1 ≤ c → c ≤ 2 → 4 * B + 18 ≤ T → κ * T ≤ (C : ℝ) →
      (∀ s ∈ S, 1 ≤ s.2) → (∀ s ∈ S, c / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      (∀ s ∈ S, dyadicShallowBaseline (H + A * Real.log 2) A T s.2 ≤ C) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T} ∩
        {ξ | C + (∑ s ∈ S, dyadicShallowBaseline (H + A * Real.log 2) A T s.2) ≤
          ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2}) ≤
        Real.exp (-(Λ / 2 * ((C / 2 : ℕ) : ℝ))) *
          ((1 - Real.exp (-(Λ / 2)))⁻¹) ^ S.card := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := finite_moment_admissible_threshold_tail hp hM hMean0 hSecond1 α hα
  refine ⟨L, ε, hL, hε, ?_⟩
  intro B hB κ hκ Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, A, hA, hTail⟩ := hBackend B hB Λ hΛ
  obtain ⟨H₀, hH₀, hLoss⟩ := ((eventually_ge_atTop H).and
    (eventually_actual_threshold_bad_mass hε hB (show 0 < κ / 2 by positivity))).exists
  refine ⟨T₀, hT₀, H₀, hH.trans hH₀, A, hA, ?_⟩
  intro S n C c T hc₁ hc₂ hT hC hu ht hScales hCut hb
  have hc : 0 < c := zero_lt_one.trans_le hc₁
  have hTnonneg : 0 ≤ T := by linarith only [hB, hT]
  let b (s : S) := dyadicShallowBaseline (H₀ + A * Real.log 2) A T s.val.2
  let t (s : Bool × ℕ) := c / (2 : ℝ) ^ s.2
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T}
  let X (s : S) (ξ : ℕ → ℝ) := shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2
  let P (s : S) (k : ℕ) (ξ : ℕ → ℝ) := shallowFilterAdmissible L ε n k (t s) ξ
  have hBad (ξ : ℕ → ℝ) (hξ : ξ ∈ G) (w : S → Fin (C + 1))
      (hw : ∀ s, w s = 0 ∨ b s ≤ (w s).val) :
      (∑ s ∈ (Finset.univ : Finset S).filter (fun s => ¬P s (w s).val ξ), ((w s).val : ℝ)) ≤ (C : ℝ) / 2 := by
    have hMin (s : S) : w s = 0 ∨ H₀ ≤ ((w s).val : ℝ) := by
      rcases hw s with hz | hBig
      · exact Or.inl hz
      · apply Or.inr
        have hBase := dyadicShallowBaseline_ge_height (H := H₀ + A * Real.log 2) hA.le hTnonneg s.val.2
        have hLog : 0 ≤ A * Real.log 2 := mul_nonneg hA.le (Real.log_nonneg (by norm_num))
        have hCast : (b s : ℝ) ≤ ((w s).val : ℝ) := Nat.cast_le.mpr hBig
        dsimp only [b] at hCast
        linarith only [hBase, hLog, hCast]
    exact (hLoss.2 L c T (zero_lt_one.trans_le hL) hc hTnonneg ξ n C S w hMin hξ).trans
      (by linarith only [hC] : κ / 2 * T ≤ (C : ℝ) / 2)
  have hJoint (w : S → Fin (C + 1)) (hw : ∀ s, w s = 0 ∨ b s ≤ (w s).val) :
      (iidCoefficientMeasure ν).real {ξ | ξ ∈ G ∧ (∀ s, (w s).val ≤ X s ξ) ∧
        (∀ s, 0 < (w s).val → P s (w s).val ξ)} ≤ Real.exp (-(Λ * ∑ s, ((w s).val : ℝ))) := by
    have hW (s : S) : w s = 0 ∨ dyadicShallowBaseline (H + A * Real.log 2) A T s.val.2 ≤ (w s).val := by
      rcases hw s with hz | hBig
      · exact Or.inl hz
      · apply Or.inr
        refine (Nat.ceil_mono ?_).trans hBig
        dsimp only [b, dyadicShallowBaseline]
        linarith only [hH₀]
    have hDyadic (s : Bool × ℕ) (_ : s ∈ S) : 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2 := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
      exact ⟨hc₁, hc₂⟩
    exact hTail S n C t T hT hu (fun _ _ => div_pos hc (by positivity)) ht hDyadic hScales hCut w hW
  have hBound := measureReal_count_excess_le_of_admissible_thresholds b
    (fun s => hb s s.property) X G P hΛ hBad hJoint
  dsimp only [b, X, G, t] at hBound
  rw [Finset.sum_coe_sort S (fun s : Bool × ℕ =>
    dyadicShallowBaseline (H₀ + A * Real.log 2) A T s.2)] at hBound
  have hX (ξ : ℕ → ℝ) : (∑ s : S,
      shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (c / (2 : ℝ) ^ s.val.2) / 2) =
      ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2 :=
    Finset.sum_coe_sort S (fun s : Bool × ℕ =>
      shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2)
  simp_rw [hX] at hBound
  simpa only [Fintype.card_coe] using hBound

end KacFiniteMomentLimitSet
