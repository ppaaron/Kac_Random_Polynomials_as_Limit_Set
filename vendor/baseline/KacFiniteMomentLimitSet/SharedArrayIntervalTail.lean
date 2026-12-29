import KacFiniteMomentLimitSet.AllShortIntervals
import KacFiniteMomentLimitSet.LocalBlockIntervalGeometry

set_option autoImplicit false

/-! Every coefficient interval in one shared array is controlled with
one exceptional event. The proof combines whole coupled blocks with two
stochastic endpoint prefixes and keeps the joint array distribution. -/

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem shared_array_all_coefficient_intervals_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B A s u : ℝ} {d : ℕ} (hd : 0 < d)
    {R : Measure (SharedGaussianArraySpace d)} [IsProbabilityMeasure R]
    (η g : SharedGaussianArraySpace d → ℕ → ℝ)
    (hη : MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)))
    (hg : MeasurePreserving g R gaussianCoefficientMeasure)
    (hIdentity : ∀ ω, η ω = concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω.2.1 k).1) ∧
      g ω = concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω.2.1 k).2))
    (hB : 0 < B) (hA : 0 ≤ A) (hs : 0 ≤ s) (hu : 0 < u) (hp : 2 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hVar : truncationVariance ν B ≤ 2)
    (hInd : iIndepFun (fun k : ℕ => fun ω : SharedGaussianArraySpace d => conditionalBlockError ν B (ω.2.1 k)) R)
    (hMgf : ∀ (k : ℕ) (t : ℝ), |t| ≤ (1 / 32 : ℝ) / Real.sqrt (d : ℝ) →
      Integrable (fun ω : SharedGaussianArraySpace d => Real.exp (t * conditionalBlockError ν B (ω.2.1 k))) R ∧
      mgf (fun ω : SharedGaussianArraySpace d => conditionalBlockError ν B (ω.2.1 k)) R t ≤
        Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - s)))) (N : ℕ) :
    R.real {ω | ∃ a ≤ N, ∃ b ≤ N, a ≤ b ∧ coefficientIntervalThreshold A s B u d a b <
      |∑ i ∈ Finset.Ico a b, (η ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * g ω i)|} ≤
        6 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
  let E (k : ℕ) (ω : SharedGaussianArraySpace d) := conditionalBlockError ν B (ω.2.1 k)
  let f (ω : SharedGaussianArraySpace d) (i : ℕ) := η ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * g ω i
  let F (ω : SharedGaussianArraySpace d) (k : ℕ) (j : Fin d) :=
    (ω.2.1 k).1 j - truncationMean ν B - Real.sqrt (truncationVariance ν B) * (ω.2.1 k).2 j
  let blockBad := {ω | ∃ a ≤ N, ∃ b ≤ N, blockIntervalThreshold A s u d a b < |∑ k ∈ Finset.Ico a b, E k ω|}
  let shortBad := {ω | ∃ a ≤ N, ∃ b ≤ N, b - a ≤ d ∧ partialBlockThreshold B u d < |∑ i ∈ Finset.Ico a b, f ω i|}
  have hEMeas (k : ℕ) : Measurable (E k) := (conditionalBlockError_measurable d ν B).comp
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  have hBlockTail : R.real blockBad ≤ 2 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) :=
    all_block_error_intervals_tail hEMeas hInd hA hd hu hMgf N
  have hShortTail : R.real shortBad ≤ 4 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) :=
    actual_conditional_short_intervals_tail hη hg hB hu hp hM hMass hVar N d
  have hCoeff (ω : SharedGaussianArraySpace d) (i : ℕ) :
      concatenateGrowingBlocks (fun _ : ℕ => hd) (F ω) i = f ω i := by
    dsimp only [f]
    rw [(hIdentity ω).1, (hIdentity ω).2]
    rfl
  have hSub : {ω | ∃ a ≤ N, ∃ b ≤ N, a ≤ b ∧ coefficientIntervalThreshold A s B u d a b <
      |∑ i ∈ Finset.Ico a b, f ω i|} ⊆ blockBad ∪ shortBad := by
    intro ω hω
    by_contra hNot
    have hNotBlock : ω ∉ blockBad := fun h => hNot (Or.inl h)
    have hNotShort : ω ∉ shortBad := fun h => hNot (Or.inr h)
    obtain ⟨a, ha, b, hb, hab, hBad⟩ := hω
    have hBlocks : ∀ k ≤ N, ∀ l ≤ N,
        |∑ i ∈ Finset.Ico k l, ∑ j : Fin d, F ω i j| ≤ blockIntervalThreshold A s u d k l := by
      intro k hk l hl
      change |∑ i ∈ Finset.Ico k l, E i ω| ≤ _
      exact not_lt.mp (fun h => hNotBlock ⟨k, hk, l, hl, h⟩)
    have hShort : ∀ x ≤ N, ∀ y ≤ N, y - x ≤ d →
        |∑ i ∈ Finset.Ico x y, concatenateGrowingBlocks (fun _ : ℕ => hd) (F ω) i| ≤ partialBlockThreshold B u d := by
      intro x hx y hy hLen
      simp_rw [hCoeff]
      exact not_lt.mp (fun h => hNotShort ⟨x, hx, y, hy, hLen, h⟩)
    have hBound := local_interval_bound_from_block_and_prefix_bounds hd (F ω) hA hs hu.le hBlocks hShort hab hb
    simp_rw [hCoeff] at hBound
    exact (not_lt_of_ge hBound) hBad
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hBlockTail hShortTail).trans_eq (by ring)))

end KacFiniteMomentLimitSet
