import KacChapterSeven.ClusterPrefix
import KacChapterSeven.MaximalBlock
import KacChapterSeven.OscillationReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def prefixExceeded (N : ℕ) (H σ : ℝ) : Set Path :=
  {ξ | ∃ i ≤ N, H ≤ |∑ j ∈ Finset.range i, σ^j * ξ j|}

theorem prefixExceeded_meas (N : ℕ) (H σ : ℝ) : MeasurableSet (prefixExceeded N H σ) := by
  unfold prefixExceeded
  simp only [setOf_exists, setOf_and]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableSet.const _).inter (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _).abs)

set_option maxHeartbeats 1200000 in
theorem prefix_crossing_bound {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {H σ : ℝ} (hH : 0 < H) (hσ : |σ| = 1) (N k : ℕ) :
    (iidCoefficientMeasure (inwardLaw m b)).real (prefixExceeded N H σ) ≤
      N * (2 / m (firstLayer k)) + N * sd m b k ^ 2 / H^2 := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  let Ω := ℕ → MarkSpace
  let P := Measure.infinitePi (fun _ : ℕ => markSpaceLaw m)
  let Y (x : Ω) (j : ℕ) := completeMarks b (x j)
  let X (j : ℕ) (x : Ω) := clusterPrefix b k (x j)
  have hY : MeasurePreserving Y P (iidCoefficientMeasure (inwardLaw m b)) := by
    refine ⟨measurable_pi_lambda _ fun i => (measurable_completeMarks b).comp (measurable_pi_apply _),?_⟩
    unfold P Y
    rw [Measure.infinitePi_map_pi _ (f := fun _ => completeMarks b) (fun _ => measurable_completeMarks b)]
    simp only [completeMarks_law hp hL,iidCoefficientMeasure]
  have hmX (j : ℕ) : Measurable (X j) :=
    (measurable_clusterPrefix b k).comp (measurable_pi_apply _)
  have hi : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => markSpaceLaw m)
    (X := fun _ => clusterPrefix b k) fun _ => measurable_clusterPrefix _ _
  have he (i : ℕ) : MeasurePreserving (fun w : Ω => w i) P (markSpaceLaw m) :=
    measurePreserving_eval_infinitePi _ _
  obtain ⟨h2,hmean,hsq⟩ := clusterPrefix_moments hp hL k
  have hX2 (i : ℕ) : MemLp (X i) 2 P := h2.comp_measurePreserving (he i)
  have hlaw (i : ℕ) : HasLaw (fun w : Ω => w i) (markSpaceLaw m) P :=
    ⟨(he i).measurable.aemeasurable,(he i).map_eq⟩
  have hX0 (i : ℕ) : (∫ w, X i w ∂P) = 0 :=
    ((hlaw i).integral_comp (measurable_clusterPrefix b k).aestronglyMeasurable).trans hmean
  have hXs (i : ℕ) : (∫ w, X i w ^ 2 ∂P) = sd m b k ^ 2 :=
    ((hlaw i).integral_comp ((measurable_clusterPrefix b k).pow_const 2).aestronglyMeasurable).trans hsq
  have hCross := signed_prefix_energy hmX hi hX2 hX0 hH.le hσ N
  have hTotal : (∑ i ∈ Finset.range N, ∫ w, X i w ^ 2 ∂P) = N * sd m b k ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => sd m b k ^ 2) (fun i _ => hXs i),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hCross' := hCross.trans_eq hTotal
  let D := {x : MarkPath | ∃ i ≥ firstLayer k, (x i).1 ≠ 0}
  let A (j : Fin N) := (fun w : Ω => (w j.val).2) ⁻¹' D
  have hD : (marks m).real D ≤ 2 / m (firstLayer k) := by
    have hm' := hm (firstLayer k)
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (by norm_num) (by linarith))
      (mark_tail_count hp hL _)
  have hA (j : Fin N) : P.real (A j) ≤ 2 / m (firstLayer k) :=
    (measureReal_preimage_le_of_preserving
      ((measurePreserving_snd (μ := gaussianReal 0 1) (ν := marks m)).comp (he j.val)) D).trans hD
  have hsub : Y ⁻¹' prefixExceeded N H σ ⊆ (⋃ j, A j) ∪ signEvent X N H σ := by
    rintro w ⟨i,hi,hbad⟩
    by_cases h : w ∈ ⋃ j, A j
    · exact Or.inl h
    right
    refine ⟨i,hi,?_⟩
    have heq (j : ℕ) (hj : j ∈ Finset.range i) : Y w j = X j w := by
      apply completeMarks_agree
      intro l hl
      by_contra hne
      exact h (mem_iUnion.mpr ⟨⟨j,(Finset.mem_range.mp hj).trans_le hi⟩,l,hl,hne⟩)
    convert hbad using 2
    exact Finset.sum_congr rfl (fun j hj => by rw [heq j hj])
  rw [← hY.measureReal_preimage (prefixExceeded_meas N H σ).nullMeasurableSet]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ ((le_div_iff₀ (by positivity)).mpr hCross')))
  apply (measureReal_iUnion_fintype_le A).trans
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => hA j).trans
  simp

end KacChapterSeven
