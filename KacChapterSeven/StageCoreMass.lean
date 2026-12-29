import KacChapterSeven.StageMicrocell
import KacSecondMomentLimitSet.SecondMomentShortAnnulusTail
import KacSecondMomentLimitSet.SecondMomentShortUnitCells
import KacSecondMomentLimitSet.SecondMomentCoreCellTail
import KacSecondMomentLimitSet.SecondMomentCoreCellTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentShortAnnulusTail.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_short_annulus_set_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∃ t₀ > 0, ∃ T₁ > 0,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (F : Finset (Bool × ℕ)) (n : ℕ) (T : ℝ),
      T₁ ≤ T → (F.card : ℝ) ≤ A * T →
      (∀ s ∈ F, 2 / (2 : ℝ) ^ s.2 ≤ t₀) →
      (∀ s ∈ F, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ F, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧
          ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ≤
        K * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, hL, hBackend⟩ := stage_dyadic_annulus_count_tail hW α hα
  let B := D + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRate : 0 < D + A * Real.log 2 :=
    add_pos_of_pos_of_nonneg hD (mul_nonneg hA (Real.log_nonneg (by norm_num)))
  obtain ⟨t₀, ht₀, δ, hδ, T₁, hT₁, hTail⟩ := hBackend B hB ρ hρ (D + A * Real.log 2) hRate
  let C := Real.exp ((2 * Real.exp 1 / L ^ 2) * 1)
  refine ⟨C + 1024, by dsimp only [C]; positivity, δ, hδ, t₀, ht₀, T₁, hT₁, ?_⟩
  intro ν _ hν F n T hTlarge hCard ht hScales hCut
  specialize hTail ν hν
  obtain ⟨hM, _, hSecond⟩ := stage_moments hν
  have hTnonneg : 0 ≤ T := (hT₁.trans_le hTlarge).le
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T}
  let E (S : Finset (Bool × ℕ)) : Set (ℕ → ℝ) := G ∩
    {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
  let O : Set (ℕ → ℝ) := {ξ | B * T ≤ ∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)}
  have hRoots : (iidCoefficientMeasure ν).real
      {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧ ξ ∈ E S} ≤ 1024 * Real.exp (-(D * T)) := by
    apply finite_subset_exponential_union_bound F E (by norm_num) hCard
    intro S hSF hSmall
    exact hTail S n T hTlarge hSmall (fun s hs => ht s (hSF hs))
      (fun s hs => hScales s (hSF hs)) (fun s hs => hCut s (hSF hs))
  have hOut : (iidCoefficientMeasure ν).real O ≤ C * Real.exp (-(D * T)) := by
    refine (forward_amplitude_budget_tail (zero_lt_one.trans_le hL) hM n (B * T)).trans ?_
    rw [hSecond]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    dsimp only [B]
    nlinarith only [hTnonneg]
  have hSub :
      {ξ : ℕ → ℝ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧
        ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ⊆
      O ∪ {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧ ξ ∈ E S} := by
    rintro ξ ⟨S, hSF, hSmall, hCount⟩
    by_cases hG : ξ ∈ G
    · exact Or.inr ⟨S, hSF, hSmall, hG, hCount⟩
    · apply Or.inl
      change B * T ≤ ∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)
      exact (lt_of_not_ge hG).le
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hOut hRoots).trans_eq (by ring)))

/- Adapted from SecondMomentShortUnitCells.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_short_unit_cell_set_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∃ t₀ > 0, ∃ T₁ > 0,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (N n : ℕ) (T a : ℝ) (σ : Bool), T₁ ≤ T → (N : ℝ) ≤ A * T → 2 ≤ a →
        (∀ s ∈ unitAnnulusRows a σ (univ : Finset (Fin N)), 2 / (2 : ℝ) ^ s.2 ≤ t₀) →
        (∀ s ∈ unitAnnulusRows a σ (univ : Finset (Fin N)), T ^ 3 ≤ (2 : ℝ) ^ s.2) →
        (∀ s ∈ unitAnnulusRows a σ (univ : Finset (Fin N)),
          ⌈16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 2) * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
        (iidCoefficientMeasure ν).real
          {ξ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
            ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
              (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)} ≤
          K * Real.exp (-(D * T)) := by
  classical
  obtain ⟨K, hK, δ, hδ, t₀, ht₀, T₁, hT₁, hTail⟩ := stage_short_annulus_set_tail hW α hα (show 0 ≤ 16 * A by positivity) (half_pos hρ) hD
  refine ⟨K, hK, δ / 16, by positivity, t₀, ht₀, T₁, hT₁, ?_⟩
  intro ν _ hν N n T a σ hT hN ha hSmall hScales hCut
  specialize hTail ν hν
  let F := unitAnnulusRows a σ (univ : Finset (Fin N))
  have hFCard : (F.card : ℝ) ≤ (16 * A) * T := by
    have hh : (F.card : ℝ) ≤ 16 * (N : ℝ) := by
      exact_mod_cast (unitAnnulusRows_card a σ (univ : Finset (Fin N))).trans_eq (by simp)
    nlinarith only [hh, hN]
  have hProbability := hTail F n T hT hFCard hSmall hScales hCut
  refine (measureReal_mono (show
      {ξ : ℕ → ℝ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ (δ / 16) * T ∧
        ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
          (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)} ⊆
      {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧
        (ρ / 2) * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} from ?_)).trans hProbability
  rintro ξ ⟨B, hB, hRoots⟩
  let S := unitAnnulusRows a σ B
  have hSSub : S ⊆ F := unitAnnulusRows_mono a σ (Finset.subset_univ _)
  have hSCard : (S.card : ℝ) ≤ δ * T := by
    have hh : (S.card : ℝ) ≤ 16 * B.card := by exact_mod_cast unitAnnulusRows_card a σ B
    nlinarith only [hh, hB]
  have hRootBound : (∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
      (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)) ≤
      2 * ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ) := by
    exact_mod_cast unit_cell_root_sum_le_annulus_rows ha α ξ n σ B
  exact ⟨S, hSSub, hSCard, by linarith only [hRoots, hRootBound]⟩

/- Adapted from SecondMomentCoreCellTail.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_core_short_cell_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (N n : ℕ) (a : ℝ) (σ : Bool), (N : ℝ) ≤ A * T → Real.exp T ≤ (n : ℝ) →
        3 * Real.log T ≤ a → a + (N : ℝ) ≤ gaussianCoreRight T →
        (iidCoefficientMeasure ν).real
          {ξ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
            ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
              (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)} ≤
          K * Real.exp (-(D * T)) := by
  obtain ⟨K, hK, δ, hδ, t₀, ht₀, T₁, _hT₁, hTail⟩ :=
    stage_short_unit_cell_set_tail hW α hα hA hρ hD
  refine ⟨K, hK, δ, hδ, ?_⟩
  filter_upwards [core_unit_annulus_rows_admissible hρ ht₀, eventually_ge_atTop T₁]
    with T hScales hT
  intro ν _ hν N n a σ hN hn ha hRight
  specialize hTail ν hν
  have hAll := hScales.2 N n a σ hn ha hRight
  exact hTail N n T a σ hT hN (hScales.1.trans ha)
    (fun s hs => (hAll s hs).1) (fun s hs => (hAll s hs).2.1) (fun s hs => (hAll s hs).2.2)

/- Adapted from SecondMomentCoreCellTail.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_core_cell_mass_control
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (N n : ℕ) (a : ℝ) (σ : Bool), (N : ℝ) ≤ A * T → Real.exp T ≤ (n : ℝ) →
        3 * Real.log T ≤ a → a + (N : ℝ) ≤ gaussianCoreRight T →
        ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤ K * Real.exp (-(D * T)) ∧
          ∀ ξ ∉ E, ∀ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T →
            (∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
              (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)) ≤ ρ * T := by
  obtain ⟨K, hK, δ, hδ, hTail⟩ := stage_core_short_cell_tail hW α hα hA hρ hD
  refine ⟨K, hK, δ, hδ, ?_⟩
  filter_upwards [hTail] with T hTail
  intro ν _ hν N n a σ hN hn ha hRight
  specialize hTail ν hν
  let Bad : Set (ℕ → ℝ) := {ξ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
    ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
      (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)}
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset (iidCoefficientMeasure ν) Bad
  have hProb : (iidCoefficientMeasure ν).real E ≤ K * Real.exp (-(D * T)) := by
    change ((iidCoefficientMeasure ν) E).toReal ≤ _
    rw [hMeasure]
    exact hTail N n a σ hN hn ha hRight
  refine ⟨E, hMeas, hProb, ?_⟩
  intro ξ hξ B hB
  exact (lt_of_not_ge (fun h => hξ (hSub ⟨B, hB, h⟩))).le

end KacChapterSeven
