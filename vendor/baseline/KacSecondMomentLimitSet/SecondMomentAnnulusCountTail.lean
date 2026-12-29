import KacSecondMomentLimitSet.SecondMomentMicrocellLargeCount
import KacFiniteMomentLimitSet.FiniteMomentAnnulusCountTail
import KacFiniteMomentLimitSet.ShallowMicrocellRootSum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3200000 in
theorem second_moment_dyadic_annulus_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ≥ 1, ∀ B ≥ 0, ∀ ρ > 0, ∀ D > 0, ∃ T₀ > 0, ∃ δ > 0, ∃ T₁ > 0,
      ∀ (S : Finset (Bool × ℕ)) (n : ℕ) (T : ℝ),
      T₁ ≤ T → (S.card : ℝ) ≤ δ * T → (∀ s ∈ S, 2 / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ Finset.range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}) ≤
        1024 * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, hL, hBackend⟩ := second_moment_microcell_large_count_tail hM hMean0 hSecond1 α hα
  refine ⟨L, hL, ?_⟩
  intro B hB ρ hρ D hD
  obtain ⟨T₀, hT₀, δ, hδ, T₁, hT₁, hTail⟩ := hBackend B hB (ρ / 1024) (by positivity) D hD
  refine ⟨T₀, hT₀, δ, hδ, T₁, hT₁, ?_⟩
  intro S n T hT hCard ht hScales hCut
  have hTnonneg : 0 ≤ T := (hT₁.trans_le hT).le
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ Finset.range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T}
  let E (j : Fin 1024) : Set (ℕ → ℝ) := G ∩
    {ξ | (ρ / 1024) * T ≤ ∑ s ∈ S,
      (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ)}
  have hEach (j : Fin 1024) : (iidCoefficientMeasure ν).real (E j) ≤ Real.exp (-(D * T)) := by
    have ht' (s : Bool × ℕ) (hs : s ∈ S) : shallowMicrocellFactor j / (2 : ℝ) ^ s.2 ≤ T₀ :=
      (div_le_div_of_nonneg_right (shallowMicrocellFactor_bounds j).2 (by positivity)).trans (ht s hs)
    have hCut' (s : Bool × ℕ) (hs : s ∈ S) :
        ⌈16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 1024) * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1 := by
      refine (Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans (hCut s hs)
      apply Nat.cast_le.mpr
      apply Nat.ceil_mono
      nlinarith only [mul_nonneg hρ.le hTnonneg]
    exact hTail S n (shallowMicrocellFactor j) T (shallowMicrocellFactor_bounds j).1
      (shallowMicrocellFactor_bounds j).2 hT hCard ht' hScales hCut'
  have hSub : G ∩ {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ⊆ ⋃ j, E j := by
    intro ξ hξ
    have hRoots := sum_log_annulus_roots_le_microcell_sums S ξ α n
    have hRootsReal : (∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)) ≤
        ∑ j : Fin 1024, ∑ s ∈ S,
          (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ) := by
      dsimp only [dyadicShallowAnnulusCount]
      exact_mod_cast hRoots
    have hSum : (∑ _j : Fin 1024, (ρ / 1024) * T) ≤
        ∑ j : Fin 1024, ∑ s ∈ S,
          (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        show (1024 : ℝ) * ((ρ / 1024) * T) = ρ * T by ring] using hξ.2.trans hRootsReal
    obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty : (Finset.univ : Finset (Fin 1024)).Nonempty) hSum
    exact Set.mem_iUnion.mpr ⟨j, hξ.1, hj⟩
  exact (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun j _ => hEach j)).trans_eq (by simp)))

end KacSecondMomentLimitSet
