import KacFiniteMomentLimitSet.FiniteMomentMicrocellCountTail
import KacFiniteMomentLimitSet.HalfCountSum
import KacFiniteMomentLimitSet.SublinearThresholdEntropy

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem finite_moment_microcell_large_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ≥ 1, ∀ B ≥ 0, ∀ ρ > 0, ∀ D > 0, ∃ T₀ > 0, ∃ δ > 0,
      ∀ (S : Finset (Bool × ℕ)) (n R : ℕ) (c T : ℝ),
      1 ≤ c → c ≤ 2 → 4 * B + 18 ≤ T → 16 ≤ ρ * T → (R : ℝ) ≤ δ * T →
      S ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range R →
      (∀ s ∈ S, 1 ≤ s.2) → (∀ s ∈ S, c / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S,
          (shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) : ℝ)}) ≤
        Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := finite_moment_microcell_count_excess_tail hp hM hMean0 hSecond1 α hα
  refine ⟨L, hL, ?_⟩
  intro B hB ρ hρ D hD
  let Λ := 64 * (D + 1) / ρ
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hGap : D < Λ * (ρ / 32) / 2 := by
    dsimp only [Λ]
    field_simp
    nlinarith only [hρ]
  obtain ⟨T₀, hT₀, H, hH, A, hA, hTail⟩ := hBackend B hB (ρ / 8) (by positivity) Λ hΛ
  have hHeight : 0 ≤ H + A * Real.log 2 := by
    have hLog := mul_nonneg hA.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith only [hH, hLog]
  obtain ⟨δb, hδb, hBaseSmall⟩ := exists_small_rounded_dyadic_baseline_sum hHeight hA.le (show 0 < ρ / 8 by positivity)
  let Q := (1 - Real.exp (-(Λ / 2)))⁻¹
  have hQ : 1 ≤ Q := by
    apply (one_le_inv₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hΛ])))).mpr
    linarith only [Real.exp_pos (-(Λ / 2))]
  obtain ⟨δe, hδe, hEntropy⟩ := exists_sublinear_threshold_entropy_budget hΛ hQ hGap
  let δ := min δb (min (δe / 2) (ρ / 8))
  have hδ : 0 < δ := lt_min hδb (lt_min (by positivity) (by positivity))
  refine ⟨T₀, hT₀, δ, hδ, ?_⟩
  intro S n R c T hc₁ hc₂ hT hρT hR hS hu ht hScales hCut
  have hTnonneg : 0 ≤ T := by linarith only [hB, hT]
  have hRbase : (R : ℝ) ≤ δb * T := hR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hTnonneg)
  have hRentropy : 2 * (R : ℝ) ≤ δe * T := by
    have hMin : δ ≤ δe / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hR' := hR.trans (mul_le_mul_of_nonneg_right hMin hTnonneg)
    linarith only [hR']
  have hRcard : 2 * (R : ℝ) ≤ ρ * T / 4 := by
    have hMin : δ ≤ ρ / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hR' := hR.trans (mul_le_mul_of_nonneg_right hMin hTnonneg)
    linarith only [hR']
  have hCard := signed_rows_card_le_twice_range hS
  let b (s : Bool × ℕ) := dyadicShallowBaseline (H + A * Real.log 2) A T s.2
  have hBase : (∑ s ∈ S, (b s : ℝ)) ≤ ρ * T / 8 := by
    simpa only [b, div_mul_eq_mul_div] using hBaseSmall T R S hTnonneg hRbase hS
  have hCaps := ceil_linear_cap_bounds hρT
  have hb (s : Bool × ℕ) (hs : s ∈ S) : b s ≤ ⌈ρ * T / 8⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (b j)) hs).trans (hBase.trans hCaps.1)
  have hBound := hTail S n ⌈ρ * T / 8⌉₊ c T hc₁ hc₂ hT
    (by simpa only [div_mul_eq_mul_div] using hCaps.1) hu ht hScales hCut hb
  have hSub :
      ({ξ : ℕ → ℝ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) : ℝ)}) ⊆
      ({ξ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ⌈ρ * T / 8⌉₊ + (∑ s ∈ S, b s) ≤
          ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2}) := by
    intro ξ hξ
    exact ⟨hξ.1, count_sum_forces_half_count_excess S
      (fun s => shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2)) b
      hCaps.2.1 hBase (hCard.trans hRcard) hξ.2⟩
  exact (measureReal_mono hSub).trans (hBound.trans
    (hEntropy T ((⌈ρ * T / 8⌉₊ / 2 : ℕ) : ℝ) S.card hTnonneg (hCard.trans hRentropy)
      (by simpa only [div_mul_eq_mul_div] using hCaps.2.2)))

end KacFiniteMomentLimitSet
