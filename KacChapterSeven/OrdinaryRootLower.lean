import KacChapterSeven.GapRegion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem dyadic_sign_samples {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ d : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      SignSamples (kacPolynomial (byDegree b w) (2^v)) b (markSample L (byLayer w))
        (ordinaryGood L m) (byLayer w) (retainedPairs L d v) := by
  have hL' : 30 ≤ L := by linarith
  have hl : 0 < L := by linarith
  filter_upwards [marked_signs hp hL] with w hw
  obtain ⟨K,hK⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop K] with d hd
  filter_upwards [layer_cutoff hL'] with v hv
  have hmono := markSample_order hp hL' (byLayer w)
  constructor
  · intro i hi hg
    obtain ⟨k,hk,hki⟩ := Finset.mem_biUnion.mp hi
    have hkd : K ≤ k := by
      have hh := hki
      unfold retained pairTrim at hh
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hh
      omega
    have hs := hK k hkd
    have hc := retained_deep hki
    have hdeg (j) (hj : j ∈ deep k) :=
      sample_before_degree hp hL hj (Finset.mem_range.mp hk) hv.2.2
    exact ⟨(radMark_bounds hl _).1,hmono hg.1 hg.2 (Nat.lt_succ_self _),
      (radMark_bounds hl _).2.le,hs _ hc.1 hg.1 _ (hdeg _ hc.1),hs _ hc.2 hg.2 _ (hdeg _ hc.2)⟩
  · intro i _ h₁ j _ h₂ hij
    exact hmono.monotoneOn h₁.2 h₂.1 hij

theorem mark_table_lower {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ v : ℕ in atTop,
      let P := kacPolynomial (byDegree b w) (2^v)
      1.34*rho L*dyadicLogScale v + realRootCount P (gapRegion m) ≤
        (realRootCount P (Icc (-1) 1):ℝ) := by
  have hm := all_scales hp (by linarith)
  have hL' : 30 ≤ L := by linarith
  have h := ae_all_iff.mpr fun d => (byLayer_preserving hm).quasiMeasurePreserving.ae
    (witness_lower hp hL' d)
  filter_upwards [dyadic_sign_samples hp hL,h] with w hw hn
  obtain ⟨d,hs,hd⟩ := (hw.and ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<60)).eventually (eventually_ge_atTop (10000*L)))).exists
  filter_upwards [hs,hn d] with v hv hq
  exact (add_le_add hq (Nat.cast_le.mpr (realRootCount_mono _
    (gap_avoids_samples hp hL hd (byLayer w) v)))).trans (ordinary_and_gap hp hL' hv)

theorem gap_count_meas (m : Path) (n : ℕ) :
    Measurable (fun u => realRootCount (kacPolynomial u n) (gapRegion m)) := by
  let E := fun k => Icc (-1:ℝ) 1 ∩ (fun x : ℝ => |x|) ⁻¹'
    Icc (layerPoint m (firstLayer k+(k+1))) (layerPoint m (firstLayer (k+1)))
  let S := fun j => ⋃ i : Fin j, E i.val
  have hc (j : ℕ) : IsCompact (S j) := isCompact_iUnion fun _ =>
    isCompact_Icc.inter_right (isClosed_Icc.preimage continuous_abs)
  have hm : Monotone S := by
    intro j k h x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i.val,i.isLt.trans_le h⟩,hi⟩
  have he : gapRegion m = ⋃ j, S j := by
    ext x
    constructor
    · rintro ⟨hx,k,hk⟩
      exact mem_iUnion.mpr ⟨k+1,mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_self _⟩,abs_le.mp hx,hk⟩⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hj
      exact ⟨abs_le.mpr hk.1,k.val,hk.2⟩
  rw [he]
  exact measurable_realRootCount_kacPolynomial_of_iUnion_compact n S hc hm

/-- The unconditional ordinary-layer contribution in C.2.2, with
the entire union of untrimmed gaps kept available for C.2.5. -/
theorem ordinary_root_lower {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) :
    ∀ᵐ u ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ v : ℕ in atTop,
      let P := kacPolynomial u (2^v)
      1.34*rho L*dyadicLogScale v + realRootCount P (gapRegion m) ≤
        (realRootCount P (Icc (-1) 1):ℝ) := by
  have hf := byDegree_preserving hp (by linarith)
  rw [← hf.map_eq]
  apply (ae_map_iff hf.measurable.aemeasurable ?_).mpr
  · exact mark_table_lower hp hL
  simp only [eventually_atTop,setOf_exists,setOf_forall]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun v =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_const.add ?_) ?_
  · exact (Measurable.of_discrete : Measurable (fun t : ℕ => (t:ℝ))).comp
      (gap_count_meas _ _)
  · exact (Measurable.of_discrete : Measurable (fun t : ℕ => (t:ℝ))).comp
      (measurable_realRootCount_kacPolynomial_of_isCompact _ isCompact_Icc)

end KacChapterSeven
