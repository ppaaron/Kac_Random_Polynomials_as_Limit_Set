import KacChapterSeven.ResampleMark

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def FreshStable (i : ℕ × ℕ) (A : Set GapWorld) :=
  ∀ z u, freshPair i z u ∈ A ↔ z ∈ A

theorem FreshStable.inter {i : ℕ × ℕ} {A C : Set GapWorld} (ha : FreshStable i A)
    (hc : FreshStable i C) : FreshStable i (A ∩ C) :=
  fun z u => and_congr (ha z u) (hc z u)

theorem interval_diameter {S : Set ℝ} {d : ℝ}
    (h : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ d) :
    intervalUniform S ≤ ENNReal.ofReal (2*d) := by
  rcases S.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  have ht : S ⊆ Icc (u-d) (u+d) := by
    intro v hv
    obtain ⟨hl,hr⟩ := abs_le.mp (h v hv u hu)
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono ht).trans ((Measure.restrict_le_self (μ:=volume)
    (s:=Icc (1:ℝ) 2) _).trans_eq ?_)
  rw [Real.volume_Icc]
  congr 1
  ring

theorem fresh_slice {m : Path} (hm : ∀ i, 2 ≤ m i)
    (P : Measure GapArray) [IsProbabilityMeasure P] {i : ℕ × ℕ}
    {A E : Set GapWorld} (ha : MeasurableSet A) (he : MeasurableSet E)
    (hf : FreshStable i A) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ z ∈ A, ∀ u v, freshPair i z u ∈ E → freshPair i z v ∈ E → |u-v| ≤ d) :
    (P.prod (tableLaw m)).real (A ∩ E) ≤ 2*d*(P.prod (tableLaw m)).real A := by
  letI := table_probability hm
  letI := uniform_prob
  let μ := P.prod (tableLaw m)
  have hp := fresh_pair_preserving hm P i
  have hl : μ (A ∩ E) ≤ ENNReal.ofReal (2*d)*μ A := by
    rw [←hp.measure_preimage (ha.inter he).nullMeasurableSet,Measure.prod_apply
      ((ha.inter he).preimage hp.measurable),←lintegral_indicator_one ha,
      ←lintegral_const_mul _ (measurable_one.indicator ha)]
    apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz,Pi.one_apply,mul_one]
      exact interval_diameter (fun u hu v hv => h z hz u v hu.2 hv.2)
    rw [Set.indicator_of_notMem hz,mul_zero]
    refine le_trans (measure_mono (t:=∅) ?_) (by simp)
    exact fun u hu => (hz ((hf z u).mp hu.1)).elim
  have hh := ENNReal.toReal_mono (by finiteness) hl
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh

end KacChapterSeven
