import KacFiniteMomentLimitSet.GrowingCutCountTail
import KacFiniteMomentLimitSet.HalfCountSum
import KacFiniteMomentLimitSet.SublinearThresholdEntropy

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem finite_moment_growing_cut_large_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ ρ > 0, ∀ D > 0,
      ∃ T₀ > 0, ∃ H ≥ 512, ∃ δ > 0,
      ∀ L : ℝ, L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (n k b : ℕ) (t : Bool × ℕ → ℝ) (T : ℝ),
      16 ≤ ρ * T → b ≤ ⌈ρ * T / 8⌉₊ → H ≤ (b : ℝ) →
      4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (b : ℝ)) →
      (k : ℝ) * Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) ≤ ε * (b : ℝ) →
      (S.card : ℝ) * (b : ℝ) ≤ ρ * T / 8 → (S.card : ℝ) ≤ δ * T →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, 8 ≤ ⌊(t s)⁻¹⌋₊) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) : ℝ)}) ≤
          Real.exp (-(D * T)) := by
  classical
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ := finite_moment_growing_cut_count_excess_tail hp hM hMean0 hSecond1 α hα
  refine ⟨L₀, ε, hL₀, hε, ?_⟩
  intro ρ hρ D hD
  let Λ := 16 * (D + 1) / ρ
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hGap : D < Λ * (ρ / 8) / 2 := by dsimp only [Λ]; field_simp; nlinarith only [hρ]
  obtain ⟨T₀, hT₀, H, hH, hTail⟩ := hBackend Λ hΛ
  let Q := (1 - Real.exp (-(Λ / 2)))⁻¹
  have hQ : 1 ≤ Q := by
    apply (one_le_inv₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hΛ])))).mpr
    linarith only [Real.exp_pos (-(Λ / 2))]
  obtain ⟨δe, hδe, hEntropy⟩ := exists_sublinear_threshold_entropy_budget hΛ hQ hGap
  let δ := min δe (ρ / 4)
  refine ⟨T₀, hT₀, H, hH, δ, lt_min hδe (by positivity), ?_⟩
  intro L hL₀L S n k b t T hρT hbC hLarge hCap hLoss hBase hCard ht htSmall hDyadic hHoles hCut
  have hT : 0 ≤ T := by nlinarith only [hρT, hρ]
  have hCard' : (S.card : ℝ) ≤ ρ * T / 4 :=
    hCard.trans (by simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right (min_le_right δe (ρ / 4)) hT)
  have hEntropyCard : (S.card : ℝ) ≤ δe * T := hCard.trans
    (mul_le_mul_of_nonneg_right (min_le_left δe (ρ / 4)) hT)
  have hCaps := ceil_linear_cap_bounds hρT
  have hBound := hTail L hL₀L S n k b ⌈ρ * T / 8⌉₊ t hbC hLarge hCap hLoss ht htSmall hDyadic hHoles hCut
  have hSub :
      ({ξ : ℕ → ℝ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) : ℝ)}) ⊆
      ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        {ξ | ⌈ρ * T / 8⌉₊ + S.card * b ≤ ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2}) := by
    intro ξ hξ
    have hCount := count_sum_forces_half_count_excess S
      (fun s => shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)) (fun _ => b)
      hCaps.2.1 (by simpa only [Finset.sum_const, nsmul_eq_mul] using hBase) hCard' hξ.2
    exact ⟨hξ.1, by simpa only [Finset.sum_const, nsmul_eq_mul] using hCount⟩
  exact (measureReal_mono hSub).trans (hBound.trans
    (hEntropy T (⌈ρ * T / 8⌉₊ : ℝ) S.card hT hEntropyCard
      (by simpa only [div_mul_eq_mul_div] using hCaps.1)))

end KacFiniteMomentLimitSet
