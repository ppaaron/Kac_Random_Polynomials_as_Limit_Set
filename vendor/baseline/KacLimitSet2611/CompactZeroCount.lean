import KacLimitSet2611.CompactZeroEvent
import KacLimitSet2611.FiniteZeroTuples

/-! Measurability of distinct-zero counts for continuous random functions on a
compact metric space. Finite zero sets are an explicit hypothesis. -/

open MeasureTheory Set TopologicalSpace Finset

namespace KacLimitSet2611

theorem measurableSet_separated_zeros {T Ω : Type*}
    [MetricSpace T] [CompactSpace T] [SecondCountableTopology T] [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => X t ω))
    (hm : ∀ t, Measurable (X t)) (n : ℕ) (ε : ℝ) :
    MeasurableSet {ω | ∃ x : separatedTupleSet T n ε, ∀ i, X (x.val i) ω = 0} := by
  letI : CompactSpace (separatedTupleSet T n ε) :=
    isCompact_iff_compactSpace.mp (isCompact_separatedTupleSet T n ε)
  have h := measurableSet_exists_zero_compact
    (fun (x : separatedTupleSet T n ε) ω => ∑ i, |X (x.val i) ω|)
    (fun ω => continuous_finset_sum univ (fun i _ =>
      ((hc ω).comp ((continuous_apply i).comp continuous_subtype_val)).abs))
    (fun x => Finset.measurable_sum univ (fun i _ => (hm (x.val i)).abs))
    (fun x ω => Finset.sum_nonneg (fun i _ => abs_nonneg (X (x.val i) ω)))
  have hz : ∀ (x : separatedTupleSet T n ε) ω,
      (∑ i, |X (x.val i) ω|) = 0 ↔ ∀ i, X (x.val i) ω = 0 := by
    intro x ω
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (X (x.val i) ω))]
    simp only [Finset.mem_univ, forall_true_left, abs_eq_zero]
  simpa only [hz] using h

theorem finite_zero_count_ge_iff_separated {T : Type*} [MetricSpace T]
    (f : T → ℝ) (hf : {t | f t = 0}.Finite) (n : ℕ) :
    n ≤ {t | f t = 0}.ncard ↔
      ∃ m : ℕ, ∃ x : separatedTupleSet T n (1 / ((m : ℝ)+1)), ∀ i, f (x.val i) = 0 := by
  rw [le_finite_ncard_iff_injective_tuple _ hf]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨m,hm⟩ := injective_tuple_has_separation x hx
    exact ⟨m,⟨x,hm⟩,hz⟩
  · rintro ⟨m,x,hz⟩
    exact ⟨x.val,separatedTuple_injective (by positivity) x,hz⟩

theorem measurable_compact_zero_count {T Ω : Type*}
    [MetricSpace T] [CompactSpace T] [SecondCountableTopology T] [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => X t ω))
    (hm : ∀ t, Measurable (X t)) (hf : ∀ ω, {t | X t ω = 0}.Finite) :
    Measurable (fun ω => {t | X t ω = 0}.ncard) := by
  apply measurable_of_Ici
  intro n
  change MeasurableSet {ω | n ≤ {t | X t ω = 0}.ncard}
  have he : {ω | n ≤ {t | X t ω = 0}.ncard} =
      {ω | ∃ m : ℕ, ∃ x : separatedTupleSet T n (1 / ((m : ℝ)+1)),
        ∀ i, X (x.val i) ω = 0} := by
    ext ω
    exact finite_zero_count_ge_iff_separated _ (hf ω) n
  rw [he]
  simpa only [← setOf_exists] using
    MeasurableSet.iUnion (fun m : ℕ => measurableSet_separated_zeros X hc hm n (1 / ((m : ℝ)+1)))

end KacLimitSet2611
