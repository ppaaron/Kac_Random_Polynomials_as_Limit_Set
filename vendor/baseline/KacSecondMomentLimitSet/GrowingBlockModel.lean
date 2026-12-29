import KacSecondMomentLimitSet.PrefixBlockAmplitude
import KacLimitSet2611.GrowingBlockProductLaw
import KacLimitSet2611.FiniteProductBlockSum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def originalGrowingPath {d : ℕ → ℕ} (hd : ∀ k, 0 < d k)
    (z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) : ℕ → ℝ :=
  concatenateGrowingBlocks hd (fun k (i : Fin (d k)) => (z k).1 i)

noncomputable def gaussianGrowingPath {d : ℕ → ℕ} (hd : ∀ k, 0 < d k)
    (z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) : ℕ → ℝ :=
  concatenateGrowingBlocks hd (fun k (i : Fin (d k)) => (z k).2 i)

theorem originalGrowingPath_preserving
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν)
    {d : ℕ → ℕ} (hd : ∀ k, 0 < d k) :
    MeasurePreserving (originalGrowingPath hd) (Measure.infinitePi (fun _ : ℕ => Q)) (iidCoefficientMeasure ν) := by
  have hFst : MeasurePreserving Prod.fst Q (iidCoefficientMeasure ν) := ⟨measurable_fst, hFirst⟩
  exact measurePreserving_concatenateGrowingBlocks hd (fun _ : ℕ => Q)
    (fun k z (i : Fin (d k)) => z.1 i)
    (fun k => (measurePreserving_iidCoefficient_finRestrict ν (d k)).comp hFst)

theorem gaussianGrowingPath_preserving
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hSecond : Q.map Prod.snd = gaussianCoefficientMeasure)
    {d : ℕ → ℕ} (hd : ∀ k, 0 < d k) :
    MeasurePreserving (gaussianGrowingPath hd) (Measure.infinitePi (fun _ : ℕ => Q)) gaussianCoefficientMeasure := by
  have hSnd : MeasurePreserving Prod.snd Q (iidCoefficientMeasure (gaussianReal 0 1)) := ⟨measurable_snd, hSecond⟩
  exact measurePreserving_concatenateGrowingBlocks hd (fun _ : ℕ => Q)
    (fun k z (i : Fin (d k)) => z.2 i)
    (fun k => (measurePreserving_iidCoefficient_finRestrict (gaussianReal 0 1) (d k)).comp hSnd)

theorem signed_prefix_le_block_amplitude (β : Bool → ℝ) {n : ℕ} (hn : 0 < n)
    (z : (ℕ → ℝ) × (ℕ → ℝ)) (σ : Bool) {r : ℕ} (hr : r ≤ n) :
    |kacSignedPrefixDifference z.1 z.2 (β σ) r| ≤ prefixBlockAmplitude β n z * Real.sqrt (n : ℝ) := by
  rw [prefixBlockAmplitude, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
  exact Finset.le_sup' (fun s : Bool × Fin (n + 1) =>
    |kacSignedPrefixDifference z.1 z.2 (β s.1) s.2.val|)
      (mem_univ (σ, (⟨r, by omega⟩ : Fin (n + 1))))

theorem growing_block_signed_prefix_le
    {d : ℕ → ℕ} (hd : ∀ k, 0 < d k) (β : Bool → ℝ)
    (z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) (k : ℕ) (σ : Bool) {r : ℕ} (hr : r ≤ d k) :
    |∑ i ∈ range r, (β σ) ^ i *
      (originalGrowingPath hd z (growingBlockStart d k + i) -
        gaussianGrowingPath hd z (growingBlockStart d k + i))| ≤
      prefixBlockAmplitude β (d k) (z k) * Real.sqrt (d k : ℝ) := by
  have hEq : (∑ i ∈ range r, (β σ) ^ i *
      (originalGrowingPath hd z (growingBlockStart d k + i) -
        gaussianGrowingPath hd z (growingBlockStart d k + i))) =
      kacSignedPrefixDifference (z k).1 (z k).2 (β σ) r := by
    apply sum_congr rfl
    intro i hi
    have hi' : i < d k := (mem_range.mp hi).trans_le hr
    have hX := concatenateGrowingBlocks_apply hd (fun l (j : Fin (d l)) => (z l).1 j) k ⟨i, hi'⟩
    have hG := concatenateGrowingBlocks_apply hd (fun l (j : Fin (d l)) => (z l).2 j) k ⟨i, hi'⟩
    change (β σ) ^ i * (concatenateGrowingBlocks hd _ _ - concatenateGrowingBlocks hd _ _) = _
    rw [hX, hG]
  rw [hEq]
  exact signed_prefix_le_block_amplitude β (hd k) (z k) σ hr

theorem growing_block_absolute_signed_prefix_le
    {d : ℕ → ℕ} (hd : ∀ k, 0 < d k) (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1)
    (z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) (k : ℕ) (σ : Bool) {r : ℕ} (hr : r ≤ d k) :
    |∑ i ∈ range r, (β σ) ^ (growingBlockStart d k + i) *
      (originalGrowingPath hd z (growingBlockStart d k + i) -
        gaussianGrowingPath hd z (growingBlockStart d k + i))| ≤
      prefixBlockAmplitude β (d k) (z k) * Real.sqrt (d k : ℝ) := by
  simp_rw [pow_add, mul_assoc]
  rw [← mul_sum, abs_mul, abs_pow, hβ σ, one_pow, one_mul]
  exact growing_block_signed_prefix_le hd β z k σ hr

end KacSecondMomentLimitSet
