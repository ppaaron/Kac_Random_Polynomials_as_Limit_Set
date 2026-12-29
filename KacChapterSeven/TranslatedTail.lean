import KacChapterSeven.EndpointConditional
import KacChapterSeven.ShortAnnuli
import KacChapterSeven.OriginTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem split_translated {m b : Path} {L A : ℝ} {n : ℕ} {z : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hv : validMarks (byLayer z))
    (ha : z ∉ advanceFailure m n A) (x : MarkTable) (σ t : ℝ) :
    translatedCount σ t n (byDegree b (splitTable m (x,z))) =
      translatedCount σ t n (restoredCoeff m b (earlyPart m b (tableLimit A n) z) x) := by
  rw [translatedCount,translatedCount,shallowLogRootCount,shallowLogRootCount]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [translateRow,split_coefficients_eval hp hL hv ha x
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem translated_tail {m b : Path} {L ρ D : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hr : 0 < ρ) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ), |σ| = 1 →
      (iidCoefficientMeasure (inwardLaw m b)).real
        {ξ | 2*endpointHeight ρ n ≤ translatedCount σ (endpointTime ρ n) n ξ} ≤ (n:ℝ)^(-D) := by
  let A := D+1
  have hA : 0 < A := by unfold A; positivity
  have hA' : -A < -D := by unfold A; linarith
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  filter_upwards [endpoint_conditional hp hL hr hA (earlyBudget_pos hL hA.le),
    eventually_ge_atTop 3,two_power_absorb hA' hA'] with n h hn hu
  intro σ hσ
  have hmap := splitTable_coefficients hp hL
  have he : MeasurableSet {ξ | 2*endpointHeight ρ n ≤ translatedCount σ (endpointTime ρ n) n ξ} :=
    measurableSet_le measurable_const (translated_meas _ _ _)
  rw [←hmap.measureReal_preimage he.nullMeasurableSet]
  apply le_trans (b:=((n:ℝ)^(-A)+(n:ℝ)^(-A))+(tableLaw m).real (advanceFailure m n A))
  · apply section_tail (he.preimage hmap.measurable) (advance_meas m n A) (by positivity)
    filter_upwards [(byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)] with z hz
    intro ha
    apply le_trans _ (h σ hσ _ _ (early_offsets hp hL hA.le hz ha (tableLimit A n)))
    refine measureReal_mono ?_
    intro x hx
    change 2*endpointHeight ρ n ≤ translatedCount σ (endpointTime ρ n) n
      (restoredCoeff m b (earlyPart m b (tableLimit A n) z) x)
    rw [←split_translated hp hL hz ha]
    exact hx
  linarith only [hu,advance_bound hp hL A hn]

end KacChapterSeven
