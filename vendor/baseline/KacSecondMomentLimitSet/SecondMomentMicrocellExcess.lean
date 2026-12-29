import KacSecondMomentLimitSet.SecondMomentThresholdTail
import KacFiniteMomentLimitSet.AdmissibleCountJointTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem second_moment_microcell_count_excess_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ B ≥ 0, ∀ κ > 0, ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H : ℕ, 512 ≤ H ∧
      ∀ (S : Finset (Bool × ℕ)) (n C : ℕ) (c T : ℝ),
      1 ≤ c → c ≤ 2 → 4 * B + 18 ≤ T → κ * T ≤ (C : ℝ) → H ≤ C →
      (∀ s ∈ S, c / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | C + H * S.card ≤ ∑ s ∈ S,
          shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2}) ≤
        Real.exp (-(Λ / 2 * ((C / 2 : ℕ) : ℝ))) *
          ((1 - Real.exp (-(Λ / 2)))⁻¹) ^ S.card := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := second_moment_admissible_threshold_tail hM hMean0 hSecond1 α hα
  refine ⟨L, ε, hL, hε, ?_⟩
  intro B hB κ hκ Λ hΛ
  obtain ⟨T₀, hT₀, Hr, hHr, hTail⟩ := hBackend B hB Λ hΛ
  obtain ⟨Hb, hHb, hLoss⟩ := ((eventually_ge_atTop Hr).and
    (eventually_amplitude_threshold_bad_mass (zero_lt_one.trans_le hL) hε hB (show 0 < κ / 2 by positivity))).exists
  let H := ⌈Hb⌉₊
  have hCastH : Hb ≤ (H : ℝ) := Nat.le_ceil Hb
  have hH : 512 ≤ H := by exact_mod_cast hHr.trans (hHb.trans hCastH)
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro S n C c T hc₁ hc₂ hT hC hHC ht hScales hCut
  have hc : 0 < c := zero_lt_one.trans_le hc₁
  have hTnonneg : 0 ≤ T := by linarith only [hB, hT]
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T}
  let X (s : S) (ξ : ℕ → ℝ) := shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (c / (2 : ℝ) ^ s.val.2) / 2
  let P (s : S) (k : ℕ) (ξ : ℕ → ℝ) := amplitudeFilterAdmissible L ε n k (c / (2 : ℝ) ^ s.val.2) ξ
  have hMin (w : S → Fin (C + 1)) (hw : ∀ s, w s = 0 ∨ H ≤ (w s).val) :
      ∀ s : S, w s = 0 ∨ Hb ≤ ((w s).val : ℝ) := by
    intro s
    rcases hw s with hz | hBig
    · exact Or.inl hz
    · exact Or.inr (hCastH.trans (Nat.cast_le.mpr hBig))
  have hBad (ξ : ℕ → ℝ) (hξ : ξ ∈ G) (w : S → Fin (C + 1))
      (hw : ∀ s, w s = 0 ∨ H ≤ (w s).val) :
      (∑ s ∈ (Finset.univ : Finset S).filter (fun s => ¬P s (w s).val ξ), ((w s).val : ℝ)) ≤ (C : ℝ) / 2 := by
    have h := hLoss.2 c T hc hTnonneg ξ n C S w (hMin w hw) hξ
    exact h.trans (by linarith only [hC] : κ / 2 * T ≤ (C : ℝ) / 2)
  have hJoint (w : S → Fin (C + 1)) (hw : ∀ s, w s = 0 ∨ H ≤ (w s).val) :
      (iidCoefficientMeasure ν).real {ξ | ξ ∈ G ∧ (∀ s, (w s).val ≤ X s ξ) ∧
        (∀ s, 0 < (w s).val → P s (w s).val ξ)} ≤ Real.exp (-(Λ * ∑ s, ((w s).val : ℝ))) := by
    have hW (s : S) : w s = 0 ∨ Hr ≤ ((w s).val : ℝ) := by
      rcases hMin w hw s with hz | hBig
      · exact Or.inl hz
      · exact Or.inr (hHb.trans hBig)
    have hDyadic (s : Bool × ℕ) (_hs : s ∈ S) :
        1 ≤ (c / (2 : ℝ) ^ s.2) * (2 : ℝ) ^ s.2 ∧
          (c / (2 : ℝ) ^ s.2) * (2 : ℝ) ^ s.2 ≤ 2 := by
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
      exact ⟨hc₁, hc₂⟩
    exact hTail S n C (fun s => c / (2 : ℝ) ^ s.2) T hT
      (fun _ _ => div_pos hc (by positivity)) ht hDyadic hScales hCut w hW
  have hBound := measureReal_count_excess_le_of_admissible_thresholds
    (fun _ : S => H) (fun _ => hHC) X G P hΛ hBad hJoint
  have hX (ξ : ℕ → ℝ) : (∑ s : S, X s ξ) =
      ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2 :=
    by simpa only [X] using (Finset.sum_coe_sort S (fun s : Bool × ℕ =>
      shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2))
  simp_rw [hX] at hBound
  simpa [G, Nat.mul_comm] using hBound

end KacSecondMomentLimitSet
