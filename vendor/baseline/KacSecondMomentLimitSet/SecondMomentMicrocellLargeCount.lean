import KacSecondMomentLimitSet.SecondMomentMicrocellExcess
import KacFiniteMomentLimitSet.HalfCountSum
import KacFiniteMomentLimitSet.SublinearThresholdEntropy

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem second_moment_microcell_large_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ≥ 1, ∀ B ≥ 0, ∀ ρ > 0, ∀ D > 0,
      ∃ t₀ > 0, ∃ δ > 0, ∃ T₁ > 0,
      ∀ (S : Finset (Bool × ℕ)) (n : ℕ) (c T : ℝ),
      1 ≤ c → c ≤ 2 → T₁ ≤ T → (S.card : ℝ) ≤ δ * T →
      (∀ s ∈ S, c / (2 : ℝ) ^ s.2 ≤ t₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S,
          (shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) : ℝ)}) ≤
        Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := second_moment_microcell_count_excess_tail hM hMean0 hSecond1 α hα
  refine ⟨L, hL, ?_⟩
  intro B hB ρ hρ D hD
  let Λ := 64 * (D + 1) / ρ
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hGap : D < Λ * (ρ / 32) / 2 := by
    dsimp only [Λ]
    field_simp
    nlinarith only [hρ]
  obtain ⟨t₀, ht₀, H, hH, hTail⟩ := hBackend B hB (ρ / 8) (by positivity) Λ hΛ
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let Q := (1 - Real.exp (-(Λ / 2)))⁻¹
  have hQ : 1 ≤ Q := by
    apply (one_le_inv₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hΛ])))).mpr
    linarith only [Real.exp_pos (-(Λ / 2))]
  obtain ⟨δe, hδe, hEntropy⟩ := exists_sublinear_threshold_entropy_budget hΛ hQ hGap
  let δ := min δe (min (ρ / (8 * H)) (ρ / 4))
  have hδ : 0 < δ := lt_min hδe (lt_min (by positivity) (by positivity))
  let T₁ := max (4 * B + 18) (max (16 / ρ) (8 * H / ρ))
  have hT₁ : 0 < T₁ := lt_of_lt_of_le (by linarith only [hB] : 0 < 4 * B + 18) (le_max_left _ _)
  refine ⟨t₀, ht₀, δ, hδ, T₁, hT₁, ?_⟩
  intro S n c T hc₁ hc₂ hTlarge hCard ht hScales hCut
  have hT : 4 * B + 18 ≤ T := (le_max_left _ _).trans hTlarge
  have hTnonneg : 0 ≤ T := (hT₁.trans_le hTlarge).le
  have hρT : 16 ≤ ρ * T := by
    have hh : 16 / ρ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hTlarge)
    have := (div_le_iff₀ hρ).mp hh
    linarith only [this]
  have hHbound : (H : ℝ) ≤ ρ * T / 8 := by
    have hh : 8 * (H : ℝ) / ρ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hTlarge)
    have := (div_le_iff₀ hρ).mp hh
    linarith only [this]
  have hBase : (∑ _s ∈ S, (H : ℝ)) ≤ ρ * T / 8 := by
    have hδH : δ ≤ ρ / (8 * H) := (min_le_right _ _).trans (min_le_left _ _)
    have hCard' := hCard.trans (mul_le_mul_of_nonneg_right hδH hTnonneg)
    have hh := mul_le_mul_of_nonneg_right hCard' hHpos.le
    have hId : (ρ / (8 * (H : ℝ)) * T) * H = ρ * T / 8 := by
      field_simp [ne_of_gt hHpos] <;> ring
    simpa only [Finset.sum_const, nsmul_eq_mul, hId] using hh
  have hCardSmall : (S.card : ℝ) ≤ ρ * T / 4 := by
    have hδρ : δ ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hh := hCard.trans (mul_le_mul_of_nonneg_right hδρ hTnonneg)
    linarith only [hh]
  have hCardEntropy : (S.card : ℝ) ≤ δe * T :=
    hCard.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hTnonneg)
  have hCaps := ceil_linear_cap_bounds hρT
  have hHC : H ≤ ⌈ρ * T / 8⌉₊ := by
    exact_mod_cast hHbound.trans hCaps.1
  have hBound := hTail S n ⌈ρ * T / 8⌉₊ c T hc₁ hc₂ hT
    (by simpa only [div_mul_eq_mul_div] using hCaps.1) hHC ht hScales hCut
  have hSub :
      ({ξ : ℕ → ℝ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) : ℝ)}) ⊆
      ({ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ⌈ρ * T / 8⌉₊ + H * S.card ≤
          ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2}) := by
    intro ξ hξ
    have hh := count_sum_forces_half_count_excess S
      (fun s => shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2)) (fun _ => H)
      hCaps.2.1 hBase hCardSmall hξ.2
    exact ⟨hξ.1, by simpa [Nat.mul_comm] using hh⟩
  exact (measureReal_mono hSub).trans (hBound.trans
    (hEntropy T ((⌈ρ * T / 8⌉₊ / 2 : ℕ) : ℝ) S.card hTnonneg hCardEntropy
      (by simpa only [div_mul_eq_mul_div] using hCaps.2.2)))

end KacSecondMomentLimitSet
