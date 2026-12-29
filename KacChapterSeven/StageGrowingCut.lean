import KacChapterSeven.StageCappedArray
import KacFiniteMomentLimitSet.GrowingCutCountTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from FiniteMomentGrowingCutRoots.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_growing_cut_joint_root_bound
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ L : ℝ, L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (h : Bool × ℕ → ℕ)
      (n k : ℕ) (t : Bool × ℕ → ℝ) (N : ℕ),
      (∀ s, 1 ≤ h s) → (∀ s ∈ S, H ≤ (h s : ℝ)) →
      (∀ s ∈ S, 4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (h s : ℝ))) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, (k : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ)) →
      (∀ s ∈ S, 8 ≤ ⌊(t s)⁻¹⌋₊) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n + 1) → n + 1 ≤ 2 ^ N →
      (iidCoefficientMeasure ν).real
        ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        ⋂ s ∈ S, {ξ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)}) ≤
          Real.exp (-(Λ * ∑ s ∈ S, (h s : ℝ))) := by
  classical
  obtain ⟨L₀, r, ρ, hL₀, hr, hρ, hρOne, hArrays⟩ := stage_centered_capped_arrays hW
  obtain ⟨η, ε, hη, _, hSmall, hε, hεη, hGap, hBase, hExponent, hKernelLoss⟩ :=
    exists_filtered_common_parameters (a₁ := 1 / 8) (b := 1 / 4) (ηmax := 1)
      (γ := 1 / 1024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨L₀, ε, hL₀, hε, ?_⟩
  intro Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, hFrozen⟩ := uniform_frozen_eliminated_root_witness_bound (Ω := ℕ → ℝ)
    hr hρ hρOne.le hη hε hεη hGap hSmall hBase hExponent hKernelLoss (M := 2) (by norm_num) hΛ
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro ν _ hν L hL₀L S h n k t N hh hLarge hCap ht htSmall hDyadic hLoss hHoles hCut hCover
  have hL : 1 ≤ L := hL₀.trans hL₀L
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hMass, hP, hXm, hInd, hBound, hCentMean, hCentSecond, hGapLaw, hMeanBudget⟩ := hArrays ν hν L hL₀L
  letI := hP
  let X := centeredCappedCoordinate ν L
  let m (i : ℕ) := truncationMean ν (outlierThreshold L i)
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k}
  have hG : MeasurableSet G := measurableSet_le (measurable_finiteOutlierIndices_card (outlierThreshold L) n) measurable_const
  have hInvariant : ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      cappedFilledRow (outlierThreshold L) z ∈ G ↔ z.1 ∈ G := by
    simpa only [G] using capped_fill_outlier_predicate_invariant L hMass n (fun J _ => J.card ≤ k)
  apply capped_fill_joint_root_probability_le_of_witness_sections (outlierThreshold L) hMass S α (fun _ => n) h t
    (fun s _ => by have hhs := hh s; omega) m G hG hInvariant (Real.exp_pos _).le
  intro a ha
  let J := finiteOutlierIndices (outlierThreshold L) n a
  have hJD : J ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
  have hJcard : J.card ≤ k := ha
  have hFilter (s : Bool × ℕ) (hs : s ∈ S) :
      (J.card : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ) := by
    have hLog : 0 ≤ Real.log (Real.exp 1 + (h s : ℝ)) := Real.log_nonneg
      (by linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1), Nat.cast_nonneg (α := ℝ) (h s)])
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJcard) hLog).trans (hLoss s hs)
  have hMeans : (∑ i ∈ Finset.range (n + 1) \ J, m i ^ 2) ≤ (2 : ℝ) ^ 2 := by
    have hBudget := capped_mean_square_budget_on_subset ν L (n + 1) (hMeanBudget (n + 1))
      (Finset.range (n + 1) \ J) Finset.sdiff_subset
    have hRatio : 2 / L ≤ (2 : ℝ) := (div_le_iff₀ hLpos).mpr (by linarith only [hL])
    exact hBudget.trans (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / L) hRatio 2)
  have hProb := hFrozen (cappedArrayMeasure ν L) X hXm hInd (show 0 ≤ 2 * L by positivity)
    hBound hCentMean hCentSecond α hα hGapLaw S h (fun _ => n) t (fun _ => J) (fun _ => J)
    (fun _ => a) (fun _ => m) N hh hLarge
    (fun s hs => by have hC := hCap s hs; linarith only [hC]) ht htSmall hDyadic hFilter hHoles
    (fun _ _ => Finset.Subset.refl _) (fun _ _ => hJD) hCut (fun _ _ => hCover) (fun _ _ => hMeans)
  simpa only [cappedArrayMeasure, X, centeredCappedCoordinate, m, J] using hProb

/- Adapted from GrowingCutCountTail.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_growing_cut_count_excess_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ L : ℝ, L₀ ≤ L → ∀ (S : Finset (Bool × ℕ)) (n k b C : ℕ) (t : Bool × ℕ → ℝ),
      b ≤ C → H ≤ (b : ℝ) → 4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (b : ℝ)) →
      (k : ℝ) * Real.log (Real.exp 1 + (C : ℝ)) ≤ ε * (b : ℝ) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, 8 ≤ ⌊(t s)⁻¹⌋₊) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        {ξ | C + S.card * b ≤ ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2}) ≤
          Real.exp (-(Λ / 2 * (C : ℝ))) * ((1 - Real.exp (-(Λ / 2)))⁻¹) ^ S.card := by
  classical
  obtain ⟨L₀, ε, hL₀, hε, hBackend⟩ := stage_growing_cut_joint_root_bound hW α hα
  refine ⟨L₀, ε, hL₀, hε, ?_⟩
  intro Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, hRoot⟩ := hBackend Λ hΛ
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro ν _ hν L hL₀L S n k b C t hbC hLarge hCap hLoss ht htSmall hDyadic hHoles hCut
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k}
  let X (s : S) (ξ : ℕ → ℝ) := shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2
  have hTail (w : S → Fin (C + 1)) (hw : ∀ s, w s = 0 ∨ b ≤ (w s).val) :
      (iidCoefficientMeasure ν).real (G ∩ {ξ | ∀ s, (w s).val ≤ X s ξ}) ≤
        Real.exp (-(Λ * ∑ s, ((w s).val : ℝ))) := by
    let F := activeThresholdRows S w
    let h := positiveThresholdHeight S w
    have hFS : F ⊆ S := activeThresholdRows_subset S w
    have hBase (s : Bool × ℕ) (hs : s ∈ F) : (b : ℝ) ≤ (h s : ℝ) :=
      Nat.cast_le.mpr (positiveThresholdHeight_active_ge_baseline S w (fun _ => b) hw hs)
    have hUpper (s : Bool × ℕ) (hs : s ∈ F) : (h s : ℝ) ≤ (C : ℝ) :=
      Nat.cast_le.mpr (positiveThresholdHeight_active_le_cap S w hs)
    have hCap' (s : Bool × ℕ) (hs : s ∈ F) : 4 * L + 4 ≤ Real.exp ((1 / 64 : ℝ) * (h s : ℝ)) :=
      hCap.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBase s hs) (by norm_num)))
    have hLoss' (s : Bool × ℕ) (hs : s ∈ F) :
        (k : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ) := by
      have hLog := Real.log_le_log (by positivity : 0 < Real.exp 1 + (h s : ℝ))
        (by linarith only [hUpper s hs] : Real.exp 1 + (h s : ℝ) ≤ Real.exp 1 + (C : ℝ))
      exact (mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg k)).trans
        (hLoss.trans (mul_le_mul_of_nonneg_left (hBase s hs) hε.le))
    have hCut' (s : Bool × ℕ) (hs : s ∈ F) : ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n + 1 :=
      (Nat.ceil_mono (mul_le_mul_of_nonneg_left (hUpper s hs) (by positivity))).trans (hCut s (hFS hs))
    have hBound := hRoot ν hν L hL₀L F h n k t (n + 1) (positiveThresholdHeight_positive S w)
      (fun s hs => hLarge.trans (hBase s hs)) hCap' (fun s hs => ht s (hFS hs))
      (fun s hs => htSmall s (hFS hs)) (fun s hs => hDyadic s (hFS hs)) hLoss'
      (fun s hs => hHoles s (hFS hs)) hCut' (Nat.le_of_lt (n + 1).lt_two_pow_self)
    have hSub : G ∩ {ξ | ∀ s, (w s).val ≤ X s ξ} ⊆ G ∩
        ⋂ s ∈ F, {ξ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)} := by
      intro ξ hξ
      refine ⟨hξ.1, Set.mem_iInter.mpr (fun s => Set.mem_iInter.mpr (fun hs => ?_))⟩
      have hsS := hFS hs
      let r : S := ⟨s, hsS⟩
      have hEq : h s = (w r).val := by
        dsimp only [h]
        rw [positiveThresholdHeight_on_active S w hs]
        exact extendedThreshold_on_subtype S w r
      change 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)
      have hCount : (w r).val ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2 := hξ.2 r
      omega
    refine (measureReal_mono hSub).trans (hBound.trans_eq ?_)
    rw [sum_positiveThresholdHeight_active S w]
  have hBound := measureReal_variable_sum_count_tail_le (fun _ : S => b) (fun _ => hbC) X G hΛ hTail
  dsimp only [X, G] at hBound
  have hSum (ξ : ℕ → ℝ) : (∑ s : S, shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2) =
      ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2 :=
    Finset.sum_coe_sort S (fun s : Bool × ℕ => shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s) / 2)
  simp_rw [hSum] at hBound
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using hBound

end KacChapterSeven
