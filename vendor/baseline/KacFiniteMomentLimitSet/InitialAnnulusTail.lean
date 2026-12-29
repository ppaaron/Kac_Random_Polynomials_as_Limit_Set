import KacFiniteMomentLimitSet.InitialAnnulusBudgets
import KacFiniteMomentLimitSet.InitialOutlierTail
import KacFiniteMomentLimitSet.GrowingCutAnnulusTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2400000 in
theorem finite_moment_initial_annulus_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ u₀ : ℕ, ∃ K > 0, ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      (iidCoefficientMeasure ν).real {ξ | ρ * T ≤
        ∑ s ∈ initialWindowRows u₀ T, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ≤
        K * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ :=
    finite_moment_growing_cut_annulus_count_tail hp.le hM hMean0 hSecond1 α hα
  obtain ⟨T₀, hT₀, H, hH, δ, hδ, hTail⟩ := hBackend ρ hρ D hD
  obtain ⟨u₀, hu₀⟩ := exists_initial_annulus_scale hT₀
  let A := 2 * D / p
  have hp0 : 0 < p := by linarith only [hp]
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hARate : (p / 2) * A = D := by dsimp only [A]; field_simp
  let K := Real.exp (finiteOutlierMomentConstant ν p) + 1024
  refine ⟨u₀, K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [eventually_initial_annulus_budgets hL₀ hA hρ hε hH hδ u₀,
    eventually_linear_cap_dyadic_degree_cut hρ, eventually_gt_atTop (0 : ℝ)]
    with T hBud hCut hT
  intro n hn
  rcases hBud with ⟨hSize, hBaseCap, hLarge, hCap, hLoss, hBase, hCard, hIndex⟩
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices
    (outlierThreshold (initialWindowCut L₀ T)) n ξ).card ≤ initialWindowOutlierCap A T}
  let O : Set (ℕ → ℝ) := {ξ | (initialWindowOutlierCap A T : ℝ) ≤
    ((finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n ξ).card : ℝ)}
  let B : Set (ℕ → ℝ) := {ξ | ρ * T ≤
    ∑ s ∈ initialWindowRows u₀ T, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
  have hSub : B ⊆ O ∪ (G ∩ B) := by
    intro ξ hξ
    by_cases hG : ξ ∈ G
    · exact Or.inr ⟨hG, hξ⟩
    · apply Or.inl
      change (initialWindowOutlierCap A T : ℝ) ≤ _
      exact_mod_cast Nat.le_of_lt (lt_of_not_ge hG)
  have hRoots : (iidCoefficientMeasure ν).real (G ∩ B) ≤ 1024 * Real.exp (-(D * T)) :=
    hTail (initialWindowCut L₀ T) (initialWindowCut_lower (zero_le_one.trans hL₀) hT.le)
      (initialWindowRows u₀ T) n (initialWindowOutlierCap A T) (initialWindowJetBaseline T) T
      hSize hBaseCap hLarge hCap hLoss hBase hCard
      (fun s hs => hu₀ s.2 (initialWindowRows_scale hs).1)
      (fun s hs => hCut (shallowUpperDyadicIndex (3 * Real.log T)) s.2 n hIndex
        (initialWindowRows_scale hs).2 hn)
  have hOut : (iidCoefficientMeasure ν).real O ≤
      Real.exp (finiteOutlierMomentConstant ν p) * Real.exp (-(D * T)) := by
    refine (initial_window_outlier_count_tail hp hM hL₀ hA hT n).trans_eq ?_
    rw [hARate, Real.exp_sub, Real.exp_neg]
    ring
  exact (measureReal_mono hSub).trans ((measureReal_union_le O (G ∩ B)).trans
    ((add_le_add hOut hRoots).trans_eq (by dsimp only [K]; ring)))

end KacFiniteMomentLimitSet
