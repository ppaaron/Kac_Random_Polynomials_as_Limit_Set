import KacChapterSeven.GaussianTail
import KacChapterSeven.BlockTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def blockEnd {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  scaledSum m (fun i => X i ω)

theorem coupling_cover {Ω : Type*} {X G : ℕ → Ω → ℝ} {m : ℕ}
    (hm : 0 < m) (a R : ℝ) :
    (univ : Set Ω) ⊆ blockFailure X G m a ∪
      ({ω | |blockEnd X m ω| ≤ a+R} ∪ {ω | R < |blockEnd G m ω|}) := by
  intro ω _
  by_cases h : ω ∈ blockFailure X G m a
  · exact Or.inl h
  right
  by_cases hr : R < |blockEnd G m ω|
  · exact Or.inr hr
  left
  have he : |∑ i ∈ Finset.range m, (1:ℝ)^i * (X i ω - G i ω)| ≤ a*√m :=
    le_of_not_gt fun hv => h ⟨1,by norm_num,m,le_rfl,hv⟩
  simp only [one_pow,one_mul,Finset.sum_sub_distrib] at he
  have hd : |blockEnd X m ω - blockEnd G m ω| ≤ a := by
    rw [blockEnd,blockEnd,scaledSum,scaledSum,← mul_sub,abs_mul,
      abs_of_pos (by positivity : 0 < (√m)⁻¹),inv_mul_le_iff₀ (by positivity),mul_comm (√m)]
    exact he
  change |blockEnd X m ω| ≤ a+R
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans hd,le_of_not_gt hr]

theorem coupling_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X G : ℕ → Ω → ℝ} {ν : Measure ℝ}
    {m : ℕ} (hm : 0 < m)
    (hx : MeasurePreserving (blockEnd X m) P (scaledSumLaw ν m))
    (hg : MeasurePreserving (blockEnd G m) P (scaledSumLaw (gaussianReal 0 1) m))
    (a : ℝ) {R : ℝ} (hr : 0 < R) :
    1 ≤ P.real (blockFailure X G m a) +
      ((iidCoefficientMeasure ν).real {x | |scaledSum m x| ≤ a+R} + 1/R^2) := by
  have hs : MeasurableSet {x : ℝ | |x| ≤ a+R} := measurableSet_le measurable_id.abs measurable_const
  have ht : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_id.abs
  have ha := (measureReal_mono (μ := P) (coupling_cover (X := X) (G := G) hm a R)).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at ha
  refine ha.trans (add_le_add_right ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)) _)
  · apply le_of_eq
    refine (hx.measureReal_preimage hs.nullMeasurableSet).trans ?_
    rw [measureReal_def,scaledSumLaw,Measure.map_apply (measurable_scaledSum m) hs]
    rfl
  · exact (hg.measureReal_preimage ht.nullMeasurableSet).trans_le (gaussian_scaled_tail hm hr)

/-- Failure of (5.8) for every coupling of the correct block marginals.
Even the laws of the two endpoint sums suffice. The probability of a
discrepancy above any fixed threshold tends to one. -/
theorem no_gaussian_coupling {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {X G : ∀ m, ℕ → Ω m → ℝ} {ν : Measure ℝ} (hv : HeavyLaw ν)
    (hx : ∀ m, 0 < m → MeasurePreserving (blockEnd (X m) m) (P m) (scaledSumLaw ν m))
    (hg : ∀ m, 0 < m →
      MeasurePreserving (blockEnd (G m) m) (P m) (scaledSumLaw (gaussianReal 0 1) m))
    (a : ℝ) :
    Tendsto (fun m => (P m).real (blockFailure (X m) (G m) m a)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hε : 0 < (1-y)/2 := by linarith
    have ht : Tendsto (fun r : ℝ => 1/r^2) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).inv_tendsto_atTop
    obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (ht.eventually (eventually_lt_nhds hε))).exists
    filter_upwards [eventually_gt_atTop (0:ℕ), (heavyLaw_escape hv (a+R)).eventually
      (eventually_lt_nhds hε)] with m hm hh
    have hb := coupling_lower hm (hx m hm) (hg m hm) a hr
    linarith only [hb,hR,hh]
  · intro y hy
    exact Eventually.of_forall fun m =>
      (measureReal_mono (subset_univ _)).trans_lt (probReal_univ.trans_lt hy)

end KacChapterSeven
