import KacChapterSeven.VarianceSchedule
import KacChapterSeven.Preservation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def unsafeDegrees (ε : ℝ) (b : ℕ) := failures (guardTest (fun _ => ε)) 0 b

theorem exterior_eventually {x : Path} (hx : ExteriorConclusion x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, normalizedRootCount x {y | 1 < |y|} n ≤ d + ε := by
  let f := normalizedRootCount x {y | 1 < |y|}
  have h : limsup f atTop = d := hx.2.1
  have hb : IsBoundedUnder (· ≤ ·) atTop f := by
    by_contra hc
    have hempty : {a | ∀ᶠ n in atTop, f n ≤ a} = ∅ :=
      eq_empty_of_forall_notMem fun a ha => hc ⟨a,ha⟩
    rw [limsup_eq,hempty,Real.sInf_empty] at h
    exact (lt_trans (by positivity : 0 < 1/π) d_gt_mean).ne h
  exact (eventually_lt_of_limsup_lt (h.trans_lt (lt_add_of_pos_right d he)) hb).mono
    fun _ hn => hn.le

/-- Pointwise convergence in (C.35), with no bound on the stage or variance.
The threshold from this result may depend on the last amplitude. -/
theorem finite_stage_tail {h L : Path} (hp : SparseParameters h L)
    (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun b => (iidCoefficientMeasure (stageLaw h L s)).real (unsafeDegrees ε b))
      atTop (𝓝 0) := by
  letI := stage_probability hp s
  let P := iidCoefficientMeasure (stageLaw h L s)
  have ha : ∀ᵐ x ∂P, ∀ᶠ b in atTop, x ∈ unsafeDegrees ε b ↔ x ∈ (∅ : Set Path) := by
    filter_upwards [finite_stage_roots hp s] with x hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hx.1 ε he).and (exterior_eventually hx.2.1 he))
    filter_upwards [eventually_ge_atTop N] with b hb
    have ht : x ∉ unsafeDegrees ε b := by
      rintro ⟨n,hn,hbad⟩
      obtain ⟨hi,ho⟩ := hN n (hb.trans hn)
      rw [Real.dist_eq] at hi
      exact hbad ⟨hi.le,ho⟩
    simp [ht]
  simpa only [measureReal_empty] using
    (tendsto_measureReal_of_ae_eventually_mem_iff (unsafeDegrees ε) ∅
      (fun b => failures_meas (guard_local (fun _ => ε)) 0 b) MeasurableSet.empty ha)

/-- Precisely the uniformity needed from Lemma C.2, specialized to the
three-point layers. The base variance is the actual second moment of W. -/
def UniformNextLayer : Prop :=
  ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h L, SparseParameters h L → ∀ s : ℕ,
      let v := ∫ y : ℝ, y^2 ∂stageLaw h L s
      (r:ℝ) + 1 ≤ v → v + h s ≤ (r:ℝ) + 2 → h s ≤ δ →
      ∀ η : ℝ, 0 < η → ∃ b : ℕ, ∀ M, SparseParameters h M → (∀ i < s, M i = L i) →
        (iidCoefficientMeasure (stageLaw h M (s+1))).real (unsafeDegrees ε b) ≤ η

theorem uniform_schedule (hu : UniformNextLayer) : UniformLayerEstimate := by
  choose δ hδ hu' using fun r : ℕ => hu r (1 / (r+1)) (by positivity)
  choose J hJ using fun r => exists_nat_gt (1 / δ r)
  have hJ' (r : ℕ) : 0 < J r :=
    Nat.cast_pos.mp ((one_div_pos.mpr (hδ r)).trans (hJ r))
  refine ⟨increment J,tolerance J,increments_schedule hJ',?_,tolerance_limit hJ',?_⟩
  · intro s
    cases s <;> rw [tolerance] <;> positivity
  · intro L hp s
    let r := epoch J s
    obtain ⟨h₁,h₂⟩ := cumulative_bounds hJ' s
    have h₃ : increment J s ≤ δ r :=
      (one_div_le (Nat.cast_pos.mpr (hJ' r)) (hδ r)).mpr (hJ r).le
    apply hu' r (increment J) L hp s _ _ h₃ _ (budget_pos s)
    · rw [stage_square hp]
      unfold r
      linarith
    · rw [stage_square hp]
      unfold r
      linarith

theorem example_three_of_C2 (hu : UniformNextLayer) : ExampleThree :=
  example_three_of_uniform (uniform_schedule hu)

end KacChapterSeven
