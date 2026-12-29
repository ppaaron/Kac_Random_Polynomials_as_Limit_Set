import KacFiniteMomentLimitSet.RevealedSparseData
import KacFiniteMomentLimitSet.KacSparseRowBridge

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem measurableSet_retainedSupport_member (m : ℕ) (p : ℝ) (n j : ℕ) :
    MeasurableSet {X : ℕ → ℝ | j ∈ retainedSupport m p n X} := by
  classical
  have he : {X : ℕ → ℝ | j ∈ retainedSupport m p n X} =
      if j ∈ range (n + 1) then {X : ℕ → ℝ | sparseCutoff m p j < |X (n - j)|} else ∅ := by
    ext X
    by_cases hj : j ∈ range (n + 1) <;> simp [retainedSupport, hj]
  rw [he]
  split_ifs
  · exact measurableSet_lt measurable_const (measurable_pi_apply (n - j)).abs
  · exact MeasurableSet.empty

theorem measurableSet_retainedSupport_eq (m : ℕ) (p : ℝ) (n : ℕ) (S : Finset ℕ) :
    MeasurableSet {X : ℕ → ℝ | retainedSupport m p n X = S} := by
  classical
  have he : {X : ℕ → ℝ | retainedSupport m p n X = S} =
      ⋂ j : ℕ, {X : ℕ → ℝ | (j ∈ retainedSupport m p n X) ↔ j ∈ S} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact Finset.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j ∈ S
  · simpa only [hj, iff_true] using measurableSet_retainedSupport_member m p n j
  · simpa only [hj, iff_false] using (measurableSet_retainedSupport_member m p n j).compl

theorem retainedSupport_measurable [MeasurableSpace (Finset ℕ)] (m : ℕ) (p : ℝ) (n : ℕ) :
    Measurable (retainedSupport m p n) :=
  measurable_to_countable' (fun S => measurableSet_retainedSupport_eq m p n S)

theorem retainedSupport_independent_signed_gaussian
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace (Finset ℕ)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} (hm : 0 < m) {p σ : ℝ} (hp : 2 < p) (hσ : |σ| = 1)
    (X : Ω → ℕ → ℝ) (G : Ω → ℤ → ℝ)
    (hData : IndepFun (fun sample => fun i => revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X sample i)) G P) :
    IndepFun (fun sample => retainedSupport m p n (X sample))
      (fun sample => gaussianSignedBackwardCoefficients n σ (G sample)) P := by
  have h := hData.comp (retainedSupport_measurable m p n)
    (gaussianSignedBackwardCoefficients_preserving n hσ).measurable
  have he : (fun sample => retainedSupport m p n (fun i =>
      revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X sample i))) =
        (fun sample => retainedSupport m p n (X sample)) := by
    funext sample
    exact retainedSupport_revealed hm hp n (X sample)
  change IndepFun (fun sample => retainedSupport m p n (fun i =>
    revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X sample i)))
    (fun sample => gaussianSignedBackwardCoefficients n σ (G sample)) P at h
  rw [he] at h
  exact h

end KacFiniteMomentLimitSet
