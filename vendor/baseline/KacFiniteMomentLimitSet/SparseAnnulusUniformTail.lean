import KacFiniteMomentLimitSet.InitialOutlierTail
import KacFiniteMomentLimitSet.InitialWindowBudgets
import KacFiniteMomentLimitSet.GrowingCutAnnulusTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2400000 in
theorem finite_moment_sparse_annulus_uniform_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (S : ℝ → Finset (Bool × ℕ))
    (hCard : Tendsto (fun T : ℝ => ((S T).card : ℝ) * (initialWindowJetBaseline T : ℝ) / T)
      atTop (𝓝 0))
    (hScale : ∀ t₀ > 0, ∀ᶠ T : ℝ in atTop, ∀ s ∈ S T, 2 / (2 : ℝ) ^ s.2 ≤ t₀)
    (hDegree : ∀ ρ > 0, ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      ∀ s ∈ S T, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      (iidCoefficientMeasure ν).real {ξ | ρ * T ≤
        ∑ s ∈ S T, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ≤ K * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ :=
    finite_moment_growing_cut_annulus_count_tail hp.le hM hMean hSecond α hα
  obtain ⟨t₀, ht₀, H, hH, δ, hδ, hTail⟩ := hBackend ρ hρ D hD
  let A := 2 * D / p
  have hp0 : 0 < p := by linarith only [hp]
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hARate : (p / 2) * A = D := by dsimp only [A]; field_simp
  let K := Real.exp (finiteOutlierMomentConstant ν p) + 1024
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [eventually_initialWindow_filter_admissible hA hρ hε (H := H),
    eventually_initialWindowCut_cap_bound hL₀,
    (tendsto_id.const_mul_atTop hρ).eventually (eventually_ge_atTop (16384 : ℝ)),
    initialWindowJetBaseline_div_linear_tendsto.eventually
      (eventually_le_nhds (show (0 : ℝ) < (ρ / 1024) / 8 by positivity)),
    hCard.eventually (eventually_le_nhds
      (lt_min (show (0 : ℝ) < (ρ / 1024) / 8 by positivity) hδ)),
    hScale t₀ ht₀, hDegree ρ hρ, eventually_gt_atTop (0 : ℝ)]
    with T hFilter hCap hSize hBaseCap hSmall hScales hDegrees hT
  intro n hn
  have hb : 1 ≤ (initialWindowJetBaseline T : ℝ) := by linarith only [hH, hFilter.1]
  have hBaseCap' : initialWindowJetBaseline T ≤ ⌈(ρ / 1024) * T / 8⌉₊ := by
    have h := (div_le_iff₀ hT).mp hBaseCap
    have hBaseReal : (initialWindowJetBaseline T : ℝ) ≤ (ρ / 1024) * T / 8 := by nlinarith only [h]
    exact_mod_cast hBaseReal.trans (Nat.le_ceil ((ρ / 1024) * T / 8))
  have hSmall' := (div_le_iff₀ hT).mp hSmall
  have hBase : ((S T).card : ℝ) * (initialWindowJetBaseline T : ℝ) ≤ (ρ / 1024) * T / 8 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left ((ρ / 1024) / 8) δ) hT.le
    nlinarith only [hSmall', h]
  have hNum : ((S T).card : ℝ) ≤ δ * T := by
    have h := mul_le_mul_of_nonneg_right (min_le_right ((ρ / 1024) / 8) δ) hT.le
    have hOne := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (S T).card)
    nlinarith only [hSmall', h, hOne]
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices
    (outlierThreshold (initialWindowCut L₀ T)) n ξ).card ≤ initialWindowOutlierCap A T}
  let O : Set (ℕ → ℝ) := {ξ | (initialWindowOutlierCap A T : ℝ) ≤
    ((finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n ξ).card : ℝ)}
  let B : Set (ℕ → ℝ) := {ξ | ρ * T ≤ ∑ s ∈ S T, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
  have hSub : B ⊆ O ∪ (G ∩ B) := by
    intro ξ hξ
    by_cases hG : ξ ∈ G
    · exact Or.inr ⟨hG, hξ⟩
    · apply Or.inl
      change (initialWindowOutlierCap A T : ℝ) ≤ _
      exact_mod_cast Nat.le_of_lt (lt_of_not_ge hG)
  have hRoots : (iidCoefficientMeasure ν).real (G ∩ B) ≤ 1024 * Real.exp (-(D * T)) :=
    hTail (initialWindowCut L₀ T) (initialWindowCut_lower (zero_le_one.trans hL₀) hT.le)
      (S T) n (initialWindowOutlierCap A T) (initialWindowJetBaseline T) T hSize hBaseCap'
      hFilter.1 hCap hFilter.2 hBase hNum hScales (hDegrees n hn)
  have hOut : (iidCoefficientMeasure ν).real O ≤
      Real.exp (finiteOutlierMomentConstant ν p) * Real.exp (-(D * T)) := by
    refine (initial_window_outlier_count_tail hp hM hL₀ hA hT n).trans_eq ?_
    rw [hARate, Real.exp_sub, Real.exp_neg]
    ring
  exact (measureReal_mono hSub).trans ((measureReal_union_le O (G ∩ B)).trans
    ((add_le_add hOut hRoots).trans_eq (by dsimp only [K]; ring)))

end KacFiniteMomentLimitSet
