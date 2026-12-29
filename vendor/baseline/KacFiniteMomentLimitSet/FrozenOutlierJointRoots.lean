import KacFiniteMomentLimitSet.CappedJointRootWitness
import KacFiniteMomentLimitSet.RevealedMeanKernelRemainder

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem frozen_outlier_joint_root_witness_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {r p η ε : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p ≤ 1)
    (hν : ∀ i z, (P.map (X i)).real (Icc (z - r) (z + r)) ≤ 1 - p)
    (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 16)
    (hGap : 8 * η ≤ (1 / 4 : ℝ) - 1 / 8) (hSmall : (1 / 8 : ℝ) + η ≤ 1 / 4)
    (hBase : 1 ≤ 16 * Real.exp 1 * (1 / 4 : ℝ) / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * (1 / 4 : ℝ) / η) + 9 * η ^ 2 / (1 / 8 : ℝ) +
      (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε ≤ 1 / 1024)
    (hKernelLoss : (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε + 25 * ε ^ 2 / (1 / 8 : ℝ) ≤ 1 / 8)
    {Lcut W M Λ : ℝ} (hLcut : 0 < Lcut) (hW : 0 ≤ W) (hM : 0 ≤ M) (hΛ : 0 < Λ) :
    ∃ T₀ > 0, ∃ H ≥ 512, ∃ A > 0,
      ∀ (S : Finset (Bool × ℕ)) (h n : Bool × ℕ → ℕ)
      (t : Bool × ℕ → ℝ) (E J : Bool × ℕ → Finset ℕ) (a m : Bool × ℕ → ℕ → ℝ) (N : ℕ) (T : ℝ),
      0 ≤ T → (∀ s, 1 ≤ h s) → (∀ s ∈ S, H ≤ (h s : ℝ)) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, ((E s).card : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ)) →
      (∀ s ∈ S, 2 * (J s).card + 8 ≤ ⌊(t s)⁻¹⌋₊) →
      (∀ s ∈ S, J s ⊆ Finset.range (n s + 1)) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n s + 1) →
      (∀ s ∈ S, n s + 1 ≤ 2 ^ N) →
      (∀ s ∈ S, ∀ i ∈ J s, outlierThreshold Lcut i < |a s i|) →
      (∀ s ∈ S, (∑ i ∈ Finset.range (n s + 1), logarithmicOutlierCost Lcut i (a s i)) ≤ W * T) →
      (∀ s ∈ S, (∑ i ∈ Finset.range (n s + 1) \ J s, m s i ^ 2) ≤ M ^ 2) →
      (∀ s ∈ S, E s = localHighKernelFilter (J s) (fun i => logarithmicOutlierCost Lcut i (a s i)) (t s) (h s : ℝ)) →
      (∀ s ∈ S, A * Real.log (Real.exp 1 + T / (1 + Real.log ((h s : ℝ) / t s))) ≤ (h s : ℝ)) →
      P.real (⋂ s ∈ S, shallowFilledRootWitnessEvent X (α s.1) (a s) (m s) (J s) (n s) (h s) (t s)) ≤
        Real.exp (-(Λ * ∑ s ∈ S, (h s : ℝ))) := by
  obtain ⟨Tr, hTr, Hr, hHr, hRoot⟩ := admissible_capped_joint_root_witness_bound
    X hX hInd hB hBound hMean hSecond α hα hr hp hpOne hν hη hε hεη hGap hSmall hBase hExponent hKernelLoss hΛ
  obtain ⟨Hm, A, hHm, hA, hRem⟩ := revealed_mean_high_kernel_remainder_small hLcut hW hM
  let T₀ := min (1 / 8 : ℝ) Tr
  let H := Hr + Hm + 8 / η + 3 / ε
  have hDivη : 0 < 8 / η := by positivity
  have hDivε : 0 < 3 / ε := by positivity
  have hH : 512 ≤ H := by dsimp only [H]; linarith only [hHr, hHm, hDivη, hDivε]
  have hHHr : Hr ≤ H := by dsimp only [H]; linarith only [hHr, hHm, hDivη, hDivε]
  have hHHm : Hm ≤ H := by dsimp only [H]; linarith only [hHr, hHm, hDivη, hDivε]
  have hHη : 8 / η ≤ H := by dsimp only [H]; linarith only [hHr, hHm, hDivη, hDivε]
  have hHε : 3 / ε ≤ H := by dsimp only [H]; linarith only [hHr, hHm, hDivη, hDivε]
  refine ⟨T₀, lt_min (by norm_num) hTr, H, hH, A, hA, ?_⟩
  intro S h n t E J a m N T hT hh hLarge ht htT hDyadic hLoss hHoles hJD hCut hCover hOut hBudget hMeanSq hFilter hScale
  apply hRoot S h n t E J a m N hh (fun s hs => hHHr.trans (hLarge s hs)) ht
    (fun s hs => (htT s hs).trans (min_le_right _ _)) hDyadic hLoss hHoles hJD hCut hCover
  intro s hs j x hx
  have hDim : 8 ≤ η * (h s : ℝ) := by
    have hq := (div_le_iff₀ hη).mp (hHη.trans (hLarge s hs))
    nlinarith only [hq]
  have hεLarge : 3 ≤ ε * (h s : ℝ) := by
    have hq := (div_le_iff₀ hε).mp (hHε.trans (hLarge s hs))
    nlinarith only [hq]
  have hBoundRem := hRem (t s) T (1 / 32) (1 / 8) (1 / 4) η ε (h s)
    (ht s hs) ((htT s hs).trans (min_le_left _ _)) hT (hHHm.trans (hLarge s hs)) (hScale s hs)
    (by norm_num) (by norm_num) hη hε hεη hGap hSmall hKernelLoss hDim hεLarge
    (a s) (m s) (α s.1) (J s) (Finset.range (n s + 1)) (hJD s hs) (hα s.1)
    (hOut s hs) (hBudget s hs) (hMeanSq s hs)
  dsimp only at hBoundRem
  rw [← hFilter s hs] at hBoundRem
  apply hBoundRem (hLoss s hs) j (x : ℂ)
  simp only [Complex.ofReal_re]
  linarith only [hx.1, ht s hs]

end KacFiniteMomentLimitSet
