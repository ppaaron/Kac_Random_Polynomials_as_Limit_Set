import KacFiniteMomentLimitSet.PartialBlockErrorTail

set_option autoImplicit false

/-! Simultaneous bounds for every short coefficient interval, derived
from the actual conditional and Gaussian product marginals. -/

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem partialBlockThreshold_mono {B u : ℝ} (hu : 0 ≤ u) {m n : ℕ} (hmn : m ≤ n) :
    partialBlockThreshold B u m ≤ partialBlockThreshold B u n := by
  unfold partialBlockThreshold
  gcongr

theorem all_short_coupling_intervals_tail
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {Y Z : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hYInd : iIndepFun Y R) (hZInd : iIndepFun Z R) {B u : ℝ} (hB : 0 < B) (hu : 0 < u)
    (hYMgf : ∀ i t, |t| ≤ 1 / (2 * B) → Integrable (fun ω => Real.exp (t * Y i ω)) R ∧
      mgf (Y i) R t ≤ Real.exp (t ^ 2 * (2 * Real.exp 1)))
    (hZMgf : ∀ i t, |t| ≤ 1 / (2 * B) → Integrable (fun ω => Real.exp (t * Z i ω)) R ∧
      mgf (Z i) R t ≤ Real.exp (t ^ 2 * (2 * Real.exp 1))) (N d : ℕ) :
    R.real {ω | ∃ a ≤ N, ∃ b ≤ N, b - a ≤ d ∧
      partialBlockThreshold B u d < |∑ i ∈ Finset.Ico a b, (Y i ω - Z i ω)|} ≤
        4 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
  let F (z : Fin (N + 1) × Fin (N + 1)) :=
    {ω | z.2.val - z.1.val ≤ d ∧ partialBlockThreshold B u d <
      |∑ i ∈ Finset.Ico z.1.val z.2.val, (Y i ω - Z i ω)|}
  have hEq : {ω | ∃ a ≤ N, ∃ b ≤ N, b - a ≤ d ∧
      partialBlockThreshold B u d < |∑ i ∈ Finset.Ico a b, (Y i ω - Z i ω)|} = ⋃ z, F z := by
    ext ω
    constructor
    · rintro ⟨a, ha, b, hb, hBad⟩
      exact mem_iUnion.mpr ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), hBad⟩
    · intro hBad
      obtain ⟨z, hz⟩ := mem_iUnion.mp hBad
      exact ⟨z.1, by omega, z.2, by omega, hz⟩
  have hOne (z : Fin (N + 1) × Fin (N + 1)) : R.real (F z) ≤ 4 * Real.exp (-u) := by
    by_cases hLen : z.2.val - z.1.val ≤ d
    · have hSub : F z ⊆ {ω | partialBlockThreshold B u (Finset.Ico z.1.val z.2.val).card <
          |∑ i ∈ Finset.Ico z.1.val z.2.val, (Y i ω - Z i ω)|} := by
        intro ω hω
        have hCard : (Finset.Ico z.1.val z.2.val).card ≤ d := by rwa [Nat.card_Ico]
        exact (partialBlockThreshold_mono hu.le hCard).trans_lt hω.2
      exact (measureReal_mono hSub).trans (coupled_partial_sum_error_tail hY hZ hYInd hZInd hB hu hYMgf hZMgf _)
    · have hEmpty : F z = ∅ := by
        ext ω
        constructor
        · intro hω
          exact False.elim (hLen hω.1)
        · intro hω
          exact False.elim hω
      rw [hEmpty]
      simp only [measureReal_empty]
      positivity
  rw [hEq]
  calc
    _ ≤ ∑ z, R.real (F z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _z : Fin (N + 1) × Fin (N + 1), 4 * Real.exp (-u) := Finset.sum_le_sum (fun z _ => hOne z)
    _ = _ := by simp [Nat.cast_add, Nat.cast_one]; ring

theorem actual_conditional_short_intervals_tail
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {η g : Ω → ℕ → ℝ} {p B u : ℝ}
    (hη : MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)))
    (hg : MeasurePreserving g R gaussianCoefficientMeasure)
    (hB : 0 < B) (hu : 0 < u) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hVar : truncationVariance ν B ≤ 2) (N d : ℕ) :
    R.real {ω | ∃ a ≤ N, ∃ b ≤ N, b - a ≤ d ∧ partialBlockThreshold B u d <
      |∑ i ∈ Finset.Ico a b, (η ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) * g ω i)|} ≤
        4 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
  have hY := conditional_path_local_mgf hη hB hp hM hMass hVar
  have hSigma : Real.sqrt (truncationVariance ν B) ^ 2 ≤ 2 := by
    rw [Real.sq_sqrt (truncationVariance_nonneg ν B)]
    exact hVar
  have hZ := gaussian_path_local_mgf hg hSigma
  exact all_short_coupling_intervals_tail
    (fun i => ((measurable_pi_apply i).comp hη.measurable).sub_const _)
    (fun i => ((measurable_pi_apply i).comp hg.measurable).const_mul _)
    hY.1 hZ.1 hB hu hY.2 (fun i t _ => hZ.2 i t) N d

end KacFiniteMomentLimitSet
