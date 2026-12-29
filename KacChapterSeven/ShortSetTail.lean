import KacChapterSeven.GridUnion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

/-- Uniform tail for small, sample-dependent subsets of a family of signed log cells. -/
theorem short_set_tail {m b : Path} {L ρ D R : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hr : 0 < ρ) (hd : 0 < D) (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (F : Finset RowIndex) (y : ℝ),
      RowGrid n (gridCap ρ n) F y → (F.card:ℝ) ≤ R*Real.log n →
      ∀ (σ : Bool → ℝ), (∀ i, |σ i| = 1) →
      (iidCoefficientMeasure (inwardLaw m b)).real (shortSet n σ y δ ρ F) ≤ (n:ℝ)^(-D) := by
  let A := D+1
  have hA : 0 < A := by unfold A; positivity
  have hA' : -A < -D := by unfold A; linarith
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  obtain ⟨δ,hδ,ht⟩ := grid_union hp hL hA.le (earlyBudget_pos hL hA.le) hr hA hR
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht,eventually_ge_atTop 3,two_power_absorb hA' hA'] with n h hn hu
  intro F y hg hf σ hσ
  have hmap := splitTable_coefficients hp hL
  have he := shortSet_meas n σ y δ ρ F
  rw [←hmap.measureReal_preimage he.nullMeasurableSet]
  apply le_trans (b:=((n:ℝ)^(-A)+(n:ℝ)^(-A))+(tableLaw m).real (advanceFailure m n A))
  · apply section_tail (he.preimage hmap.measurable) (advance_meas m n A) (by positivity)
    filter_upwards [(byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)] with z hz
    intro ha
    apply le_trans _ (h F y hg hf σ hσ _ _ (early_offsets hp hL hA.le hz ha (tableLimit A n)))
    refine measureReal_mono ?_
    rintro x ⟨S,hS,hsize,hcount⟩
    refine ⟨S,hS,hsize,?_⟩
    simp_rw [split_signedCell hp hL hz ha x σ y] at hcount
    exact hcount
  linarith only [hu,advance_bound hp hL A hn]

end KacChapterSeven
