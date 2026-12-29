import KacFiniteMomentLimitSet.GrowingCutLargeCount
import KacFiniteMomentLimitSet.AnnulusTailAggregation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2600000 in
theorem finite_moment_growing_cut_annulus_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ ρ > 0, ∀ D > 0,
      ∃ T₀ > 0, ∃ H ≥ 512, ∃ δ > 0,
      ∀ L : ℝ, L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (n k b : ℕ) (T : ℝ),
      16384 ≤ ρ * T → b ≤ ⌈(ρ / 1024) * T / 8⌉₊ → H ≤ (b : ℝ) →
      4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (b : ℝ)) →
      (k : ℝ) * Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) ≤ ε * (b : ℝ) →
      (S.card : ℝ) * (b : ℝ) ≤ (ρ / 1024) * T / 8 → (S.card : ℝ) ≤ δ * T →
      (∀ s ∈ S, 2 / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}) ≤
          1024 * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ := finite_moment_growing_cut_large_count_tail hp hM hMean0 hSecond1 α hα
  refine ⟨L₀, ε, hL₀, hε, ?_⟩
  intro ρ hρ D hD
  obtain ⟨Tc, hTc, H, hH, δ, hδ, hTail⟩ := hBackend (ρ / 1024) (by positivity) D hD
  let T₀ := min Tc (1 / 8)
  refine ⟨T₀, lt_min hTc (by norm_num), H, hH, δ, hδ, ?_⟩
  intro L hL₀L S n k b T hρT hbC hLarge hCap hLoss hBase hCard ht hCut
  have hT : 0 ≤ T := by nlinarith only [hρT, hρ]
  have hC : ⌈(ρ / 1024) * T / 8⌉₊ ≤ ⌈ρ * T / 8⌉₊ :=
    Nat.ceil_mono (by nlinarith only [mul_nonneg hρ.le hT])
  have hLoss' : (k : ℝ) * Real.log (Real.exp 1 + (⌈(ρ / 1024) * T / 8⌉₊ : ℝ)) ≤ ε * (b : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by have h := Nat.cast_le (α := ℝ).mpr hC; linarith only [h])) (Nat.cast_nonneg k)).trans hLoss
  apply measureReal_signed_annulus_tail_le_microcells S α n _ (ρ * T) (Real.exp (-(D * T)))
  intro j
  let t (s : Bool × ℕ) := shallowMicrocellScale ((2 : ℝ) ^ s.2) j
  have htPos (s : Bool × ℕ) : 0 < t s := shallowMicrocellScale_positive (by positivity) j
  have htSmall (s : Bool × ℕ) (hs : s ∈ S) : t s ≤ T₀ :=
    (div_le_div_of_nonneg_right (shallowMicrocellFactor_bounds j).2 (by positivity)).trans (ht s hs)
  have hDyadic (s : Bool × ℕ) (_ : s ∈ S) : 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2 := by
    dsimp only [t, shallowMicrocellScale]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
    exact shallowMicrocellFactor_bounds j
  have hHoles (s : Bool × ℕ) (hs : s ∈ S) : 8 ≤ ⌊(t s)⁻¹⌋₊ := by
    apply Nat.le_floor
    change (8 : ℝ) ≤ (t s)⁻¹
    rw [← one_div]
    apply (le_div_iff₀ (htPos s)).mpr
    have h := (htSmall s hs).trans (min_le_right Tc (1 / 8))
    linarith only [h]
  have hCut' (s : Bool × ℕ) (hs : s ∈ S) :
      ⌈16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 1024) * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1 :=
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hC) (by positivity))).trans (hCut s hs)
  have hBound := hTail L hL₀L S n k b t T (by linarith only [hρT]) hbC hLarge hCap hLoss' hBase hCard
    (fun s _ => htPos s) (fun s hs => (htSmall s hs).trans (min_le_left _ _)) hDyadic hHoles hCut'
  simpa only [t, div_mul_eq_mul_div] using hBound

end KacFiniteMomentLimitSet
