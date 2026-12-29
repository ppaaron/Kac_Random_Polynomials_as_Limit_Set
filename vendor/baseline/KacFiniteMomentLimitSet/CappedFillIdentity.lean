import KacFiniteMomentLimitSet.CappedRowFilling
import KacFiniteMomentLimitSet.ConditionalCoefficientSplit
import KacFiniteMomentLimitSet.ShallowLogRootCount
import KacFiniteMomentLimitSet.CappedJointRootWitness

set_option autoImplicit false

open MeasureTheory Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def finiteOutlierIndices (τ : ℕ → ℝ) (n : ℕ) (a : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun i => τ i < |a i|)

theorem cappedFilledRow_measurable (τ : ℕ → ℝ) : Measurable (cappedFilledRow τ) :=
  reconstructHeterogeneousArray_measurable (fun i => truncationSet_measurable (τ i))

theorem filledCenteredCoefficient_eq_cappedFilledRow_on_range
    (τ : ℕ → ℝ) (n : ℕ) (a η m : ℕ → ℝ) {i : ℕ} (hi : i ∈ Finset.range (n + 1)) :
    filledCenteredCoefficient (finiteOutlierIndices τ n a) a m (fun j => η j - m j) i =
      cappedFilledRow τ (a, η) i := by
  classical
  by_cases hx : |a i| ≤ τ i
  · have hNot : ¬τ i < |a i| := not_lt.mpr hx
    simp only [filledCenteredCoefficient, finiteOutlierIndices, Finset.mem_filter, hi,
      true_and, hNot, ite_false, cappedFilledRow, reconstructHeterogeneousArray,
      conditionalReconstruct, truncationSet, Set.mem_setOf_eq, if_pos hx]
    ring
  · have hOut : τ i < |a i| := lt_of_not_ge hx
    simp only [filledCenteredCoefficient, finiteOutlierIndices, Finset.mem_filter, hi,
      true_and, hOut, ite_true, cappedFilledRow, reconstructHeterogeneousArray,
      conditionalReconstruct, truncationSet, Set.mem_setOf_eq, if_neg hx]

theorem kacPolynomial_phase_filled_eq
    (τ : ℕ → ℝ) (n : ℕ) (a η m α : ℕ → ℝ) :
    kacPolynomial (fun i => α i * filledCenteredCoefficient (finiteOutlierIndices τ n a) a m (fun j => η j - m j) i) n =
      kacPolynomial (fun i => α i * cappedFilledRow τ (a, η) i) n := by
  unfold kacPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [filledCenteredCoefficient_eq_cappedFilledRow_on_range τ n a η m hi]

theorem capped_filled_root_count_event_subset_witness
    (τ : ℕ → ℝ) (n h : ℕ) (hh : 0 < h) (t : ℝ) (a m α : ℕ → ℝ) :
    {η : ℕ → ℝ | 2 * h ≤ shallowLogRootCount (fun i => α i * cappedFilledRow τ (a, η) i) n t} ⊆
      shallowFilledRootWitnessEvent (fun i η => η i - m i) α a m (finiteOutlierIndices τ n a) n h t := by
  intro η hCount
  have hPoly := kacPolynomial_phase_filled_eq τ n a η m α
  have hCount' : 2 * h ≤ shallowLogRootCount
      (fun i => α i * filledCenteredCoefficient (finiteOutlierIndices τ n a) a m (fun j => η j - m j) i) n t := by
    simpa only [shallowLogRootCount, hPoly] using hCount
  exact exists_ordered_log_root_witness_of_count _ n (2 * h) t (by omega) hCount'

end KacFiniteMomentLimitSet
