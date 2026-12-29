import KacLimitSet2611.ExponentialCoefficientLaw

/-! Arbitrarily small probability of a small magnitude conditional on
having a nonzero coefficient, even for a law with an atom at zero. -/
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem exists_small_nonzero_mass_ratio_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν ({0}ᶜ : Set ℝ) ≠ 0) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ b : ℝ, 0<b ∧ ν {x : ℝ | x ≠ 0 ∧ |x| < b}/ν ({0}ᶜ : Set ℝ) ≤ q := by
  let b (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  let E (n : ℕ) := {x : ℝ | x≠0 ∧ |x|<b n}
  have hb (n : ℕ) : 0<b n := inv_pos.mpr (by positivity)
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_singleton (0:ℝ)).compl.inter
      (measurableSet_lt measurable_id.abs measurable_const)
  have hanti : Antitone E := by
    intro j k hjk x hx
    refine ⟨hx.1,hx.2.trans_le ?_⟩
    apply inv_anti₀ (by positivity : 0 < (j:ℝ)+1)
    exact add_le_add_left (Nat.cast_le.mpr hjk) _
  have hempty : (⋂ n, E n)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx₀ := (mem_iInter.mp hx 0).1
    obtain ⟨k,hk⟩ := exists_nat_gt (|x|⁻¹)
    have h : b k ≤ |x| := by
      unfold b
      rw [←inv_inv |x|]
      apply inv_anti₀ (inv_pos.mpr (abs_pos.mpr hx₀))
      linarith
    exact (not_lt_of_ge h) (mem_iInter.mp hx k).2
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hm n).nullMeasurableSet) hanti
    ⟨0,measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  have hq' : 0 < q*ν ({0}ᶜ : Set ℝ) := ENNReal.mul_pos hq.ne' hν
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_le_nhds hq')).exists
  exact ⟨b n,hb n,ENNReal.div_le_of_le_mul hn⟩

end KacLimitSet2611

