import KacFiniteMomentLimitSet.FiniteMomentMicrocellLargeCount
import KacFiniteMomentLimitSet.ShallowMicrocellRootSum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def dyadicShallowAnnulusCount (α : Bool → ℕ → ℝ) (ξ : ℕ → ℝ)
    (n : ℕ) (s : Bool × ℕ) : ℕ :=
  realRootCount (kacPolynomial (fun i => α s.1 i * ξ i) n)
    ((fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ s.2) (2 / (2 : ℝ) ^ s.2))

theorem measurable_dyadicShallowAnnulusCount (α : Bool → ℕ → ℝ) (n : ℕ) (s : Bool × ℕ) :
    Measurable (fun ξ => dyadicShallowAnnulusCount α ξ n s) := by
  apply (measurable_realRootCount_kacPolynomial_of_isCompact n
    (isCompact_Icc.image (Real.continuous_exp.comp continuous_neg))).comp
  exact measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply i))

set_option maxHeartbeats 3200000 in
theorem finite_moment_dyadic_annulus_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ≥ 1, ∀ B ≥ 0, ∀ ρ > 0, ∀ D > 0, ∃ T₀ > 0, ∃ δ > 0,
      ∀ (S : Finset (Bool × ℕ)) (n R : ℕ) (T : ℝ),
      4 * B + 18 ≤ T → 16384 ≤ ρ * T → (R : ℝ) ≤ δ * T →
      S ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range R →
      (∀ s ∈ S, 1 ≤ s.2) → (∀ s ∈ S, 2 / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}) ≤
        1024 * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, hL, hBackend⟩ := finite_moment_microcell_large_count_tail hp hM hMean0 hSecond1 α hα
  refine ⟨L, hL, ?_⟩
  intro B hB ρ hρ D hD
  obtain ⟨T₀, hT₀, δ, hδ, hTail⟩ := hBackend B hB (ρ / 1024) (by positivity) D hD
  refine ⟨T₀, hT₀, δ, hδ, ?_⟩
  intro S n R T hT hρT hR hS hu ht hScales hCut
  have hTnonneg : 0 ≤ T := by linarith only [hB, hT]
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T}
  let E (j : Fin 1024) : Set (ℕ → ℝ) := G ∩
    {ξ | (ρ / 1024) * T ≤ ∑ s ∈ S,
      (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ)}
  have hEach (j : Fin 1024) : (iidCoefficientMeasure ν).real (E j) ≤ Real.exp (-(D * T)) := by
    have hρT' : 16 ≤ (ρ / 1024) * T := by linarith only [hρT]
    have ht' (s : Bool × ℕ) (hs : s ∈ S) : shallowMicrocellFactor j / (2 : ℝ) ^ s.2 ≤ T₀ :=
      (div_le_div_of_nonneg_right (shallowMicrocellFactor_bounds j).2 (by positivity)).trans (ht s hs)
    have hCut' (s : Bool × ℕ) (hs : s ∈ S) :
        ⌈16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 1024) * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1 := by
      refine (Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans (hCut s hs)
      apply Nat.cast_le.mpr
      apply Nat.ceil_mono
      nlinarith only [mul_nonneg hρ.le hTnonneg]
    exact hTail S n R (shallowMicrocellFactor j) T (shallowMicrocellFactor_bounds j).1
      (shallowMicrocellFactor_bounds j).2 hT hρT' hR hS hu ht' hScales hCut'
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

end KacFiniteMomentLimitSet
