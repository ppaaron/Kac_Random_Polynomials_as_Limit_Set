import KacChapterSeven.MarkTable

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

/-- The remaining estimates in C.2.2 and C.2.5. Good events are local to a cluster.
The root estimate for the complementary set must hold on the same sample. -/
def SignAndGap (L : ℝ) (m b : Path) : Prop :=
  ∀ ε > (0:ℝ), ∃ (d : ℕ) (G : ℕ → Set MarkColumns), ReliableColumns m G d ∧
    ∀ᵐ w ∂tableLaw m, ∀ᶠ v : ℕ in atTop, ∃ y : Path,
      let P := kacPolynomial (byDegree b w) (2^v)
      let S := retainedPairs L d v
      SignSamples P b y G (byLayer w) S ∧
      (gapShare L * (1/π) - ε)*dyadicLogScale v ≤
        (realRootCount P (unmarkedRegion G (byLayer w) y S) : ℝ)

theorem lower_of_sign_gap {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hg : SignAndGap L m b) : DyadicLower L (inwardLaw m b) := by
  intro ε hε
  obtain ⟨d,G,hgood,h⟩ := hg ε hε
  have hm := all_scales hp (by linarith)
  have hf := byDegree_preserving hp hL
  have he : MeasurableSet {u : Path | ∀ᶠ v : ℕ in atTop, floorI L - ε ≤ inner u (2^v)} := by
    simp only [eventually_atTop,setOf_exists,setOf_forall]
    refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun v =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const ?_
    exact ((Measurable.of_discrete : Measurable (fun t : ℕ => (t:ℝ))).comp
      (measurable_realRootCount_kacPolynomial_of_isCompact _ isCompact_Icc)).div_const _
  rw [← hf.map_eq,ae_map_iff hf.measurable.aemeasurable he]
  have hfreq := (byLayer_preserving hm).quasiMeasurePreserving.ae
    (ordinary_layer_lower hp hL hgood)
  filter_upwards [h,hfreq] with w hw hw'
  filter_upwards [hw,hw',eventually_gt_atTop 0] with v hv hv' hpos
  obtain ⟨y,hs,hgap⟩ := hv
  have htotal := ordinary_and_gap hp hL hs
  have ht : 0 < dyadicLogScale v := by
    rw [dyadicLogScale_eq]
    exact mul_pos (Nat.cast_pos.mpr hpos) (Real.log_pos (by norm_num))
  have hlog : Real.log (↑((2:ℕ)^v):ℝ) = dyadicLogScale v := by
    rw [dyadicLogScale_eq]
    push_cast
    rw [Real.log_pow]
  rw [inner,normalizedRootCount,hlog,le_div_iff₀ ht,floorI]
  linarith only [hgap,hv',htotal]

def InwardAnalyticEstimates : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ m b, InwardParameters L m b →
    InwardChernoff L (inwardLaw m b) ∧ SignAndGap L m b

theorem example_two_of_sign_gap (h : InwardAnalyticEstimates) : ExampleTwo := by
  apply example_two_of_two_estimates
  filter_upwards [h,eventually_ge_atTop (30:ℝ)] with L hv hL
  intro m b hp
  exact ⟨(hv m b hp).1,lower_of_sign_gap hp hL (hv m b hp).2⟩

end KacChapterSeven
