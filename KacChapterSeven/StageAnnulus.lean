import KacChapterSeven.StageGrowingCut
import KacSecondMomentLimitSet.InitialAnnulusTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from GrowingCutLargeCount.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_growing_cut_large_count_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ ρ > 0, ∀ D > 0,
      ∃ T₀ > 0, ∃ H ≥ 512, ∃ δ > 0,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ L : ℝ, L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (n k b : ℕ) (t : Bool × ℕ → ℝ) (T : ℝ),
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
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ := stage_growing_cut_count_excess_tail hW α hα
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
  intro ν _ hν L hL₀L S n k b t T hρT hbC hLarge hCap hLoss hBase hCard ht htSmall hDyadic hHoles hCut
  have hT : 0 ≤ T := by nlinarith only [hρT, hρ]
  have hCard' : (S.card : ℝ) ≤ ρ * T / 4 :=
    hCard.trans (by simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right (min_le_right δe (ρ / 4)) hT)
  have hEntropyCard : (S.card : ℝ) ≤ δe * T := hCard.trans
    (mul_le_mul_of_nonneg_right (min_le_left δe (ρ / 4)) hT)
  have hCaps := ceil_linear_cap_bounds hρT
  have hBound := hTail ν hν L hL₀L S n k b ⌈ρ * T / 8⌉₊ t hbC hLarge hCap hLoss ht htSmall hDyadic hHoles hCut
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

/- Adapted from GrowingCutAnnulusTail.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_growing_cut_annulus_count_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ ρ > 0, ∀ D > 0,
      ∃ T₀ > 0, ∃ H ≥ 512, ∃ δ > 0,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ L : ℝ, L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (n k b : ℕ) (T : ℝ),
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
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ := stage_growing_cut_large_count_tail hW α hα
  refine ⟨L₀, ε, hL₀, hε, ?_⟩
  intro ρ hρ D hD
  obtain ⟨Tc, hTc, H, hH, δ, hδ, hTail⟩ := hBackend (ρ / 1024) (by positivity) D hD
  let T₀ := min Tc (1 / 8)
  refine ⟨T₀, lt_min hTc (by norm_num), H, hH, δ, hδ, ?_⟩
  intro ν _ hν L hL₀L S n k b T hρT hbC hLarge hCap hLoss hBase hCard ht hCut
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
  have hBound := hTail ν hν L hL₀L S n k b t T (by linarith only [hρT]) hbC hLarge hCap hLoss' hBase hCard
    (fun s _ => htPos s) (fun s hs => (htSmall s hs).trans (min_le_left _ _)) hDyadic hHoles hCut'
  simpa only [t, div_mul_eq_mul_div] using hBound

/- Adapted from InitialAnnulusTail.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_initial_annulus_count_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ u₀ : ℕ, ∃ K > 0, ∀ᶠ T : ℝ in atTop,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      (iidCoefficientMeasure ν).real {ξ | ρ * T ≤
        ∑ s ∈ initialWindowRows u₀ T, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ≤
        K * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ :=
    stage_growing_cut_annulus_count_tail hW α hα
  obtain ⟨T₀, hT₀, H, hH, δ, hδ, hTail⟩ := hBackend ρ hρ D hD
  obtain ⟨u₀, hu₀⟩ := exists_initial_annulus_scale hT₀
  let A := D
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hARate : A = D := rfl
  let K := Real.exp 1 + 1024
  refine ⟨u₀, K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [eventually_initial_annulus_budgets hL₀ hA hρ hε hH hδ u₀,
    eventually_linear_cap_dyadic_degree_cut hρ, eventually_gt_atTop (0 : ℝ)]
    with T hBud hCut hT
  intro ν _ hν n hn
  obtain ⟨hM,_,hSecond1⟩ := stage_moments hν
  specialize hTail ν hν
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
      Real.exp ((∫ x : ℝ, x ^ 2 ∂ν)) * Real.exp (-(D * T)) := by
    refine (second_moment_initial_window_outlier_count_tail hM hL₀ hA hT n).trans_eq ?_
    rw [hARate, Real.exp_sub, Real.exp_neg]
    ring
  exact (measureReal_mono hSub).trans ((measureReal_union_le O (G ∩ B)).trans
    ((add_le_add hOut hRoots).trans_eq (by dsimp only [K]; rw [hSecond1]; ring)))

end KacChapterSeven
