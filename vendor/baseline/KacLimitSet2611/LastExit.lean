import KacLimitSet2611.ResetRectangle

/-! An elementary last-exit proof of recurrence from divergent return probabilities.
The regeneration factorization is kept explicit here and discharged for iid walks separately. -/

open Filter MeasureTheory
open scoped ENNReal

namespace KacLimitSet2611

def lastExit {Ω S : Type*} (W : ℕ → Ω → S) (s : S) (n : ℕ) : Set Ω :=
  {ω | W n ω = s ∧ ∀ k, n < k → W k ω ≠ s}

theorem lastExit_pairwise_disjoint {Ω S : Type*} (W : ℕ → Ω → S) (s : S) :
    Pairwise (fun n m => Disjoint (lastExit W s n) (lastExit W s m)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro ω hn hm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact hn.2 m h hm.1
  · exact hm.2 n h hn.1

theorem measurableSet_lastExit {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] {W : ℕ → Ω → S}
    (hm : ∀ n, Measurable (W n)) (s : S) (n : ℕ) : MeasurableSet (lastExit W s n) := by
  have ht : MeasurableSet (⋂ k, ⋂ (_ : n < k), {ω | W k ω ≠ s}) :=
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (hm k (measurableSet_singleton s)).compl
  convert (hm n (measurableSet_singleton s)).inter ht using 1
  ext ω
  simp [lastExit]

/-- A positive escape probability contradicts a divergent sum of return probabilities. -/
theorem escape_probability_eq_zero_of_divergent_returns {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → S} {s : S}
    (hm : ∀ n, Measurable (W n)) {q : ℝ≥0∞}
    (hlast : ∀ n, μ (lastExit W s n) = μ {ω | W n ω = s} * q)
    (hdiv : ∑' n, μ {ω | W n ω = s} = ⊤) : q = 0 := by
  by_contra hq
  have hsum := measure_iUnion (μ := μ) (lastExit_pairwise_disjoint W s)
    (measurableSet_lastExit hm s)
  simp_rw [hlast] at hsum
  rw [ENNReal.tsum_mul_right, hdiv, ENNReal.top_mul hq] at hsum
  have hle := prob_le_one (μ := μ) (s := ⋃ n, lastExit W s n)
  rw [hsum] at hle
  exact (not_le_of_gt (by simp : (1 : ℝ≥0∞) < ⊤)) hle

/-- This implication uses disjoint last exits; it does not assume independent return events. -/
theorem ae_frequent_returns_of_last_exit_factorization {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → S} {s : S}
    (hm : ∀ n, Measurable (W n)) (hzero : ∀ ω, W 0 ω = s) {q : ℝ≥0∞}
    (hlast : ∀ n, μ (lastExit W s n) = μ {ω | W n ω = s} * q)
    (hdiv : ∑' n, μ {ω | W n ω = s} = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, W n ω = s := by
  have hq := escape_probability_eq_zero_of_divergent_returns hm hlast hdiv
  have hnull (n : ℕ) : μ (lastExit W s n) = 0 := by rw [hlast, hq, mul_zero]
  have hae : ∀ᵐ ω ∂μ, ∀ n, ω ∉ lastExit W s n :=
    ae_all_iff.mpr (fun n => by simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hnull n)
  filter_upwards [hae] with ω hω
  apply frequently_atTop.mpr
  intro N
  induction N with
  | zero => exact ⟨0, le_rfl, hzero ω⟩
  | succ N ih =>
      obtain ⟨n, hn, hret⟩ := ih
      have hnext : ∃ k, n < k ∧ W k ω = s := by
        by_contra h
        apply hω n
        refine ⟨hret, ?_⟩
        intro k hk heq
        exact h ⟨k, hk, heq⟩
      obtain ⟨k, hk, hretk⟩ := hnext
      exact ⟨k, by omega, hretk⟩

end KacLimitSet2611
