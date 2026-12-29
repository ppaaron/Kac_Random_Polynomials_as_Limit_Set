import KacChapterSeven.DiagonalTransfer
import KacChapterSeven.PaperStatements

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def guardTest (ε : Path) : Test := fun s n =>
  {x | |normalizedRootCount x (Icc (-1) 1) n - 1/π| ≤ ε s ∧
    normalizedRootCount x {y | 1 < |y|} n ≤ d + ε s}

theorem guard_local (ε : Path) : LocalTest (guardTest ε) := by
  constructor
  · intro s n
    have hm : Measurable (fun x => normalizedRootCount x (Icc (-1) 1) n) :=
      ((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
        (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)).div_const _
    exact (measurableSet_le (hm.sub_const _).abs measurable_const).inter
      (measurableSet_le (measurable_normalizedRootCount_exterior n) measurable_const)
  · intro s n x y he
    simp only [guardTest, mem_setOf_eq, count_eq_prefix he]

theorem degree_in_window {m : ℕ → ℕ} (hm : StrictMono m) {a n : ℕ} (hn : m a ≤ n) :
    ∃ i ≥ a, m i ≤ n ∧ n < m (i+1) := by
  let P := fun i => m i ≤ n
  let i := Nat.findGreatest P n
  have h : a ≤ n := (hm.id_le a).trans hn
  refine ⟨i,Nat.le_findGreatest (P := P) h hn,Nat.findGreatest_spec (P := P) h hn,?_⟩
  by_contra! he
  exact (Nat.not_succ_le_self i) (Nat.le_findGreatest (P := P) ((hm.id_le _).trans he) he)

theorem guard_limits {m : ℕ → ℕ} {ε x : Path} (hm : StrictMono m)
    (ht : Tendsto ε atTop (𝓝 0)) (hw : ∀ᶠ s in atTop, x ∈ window m (guardTest ε) s) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      |normalizedRootCount x (Icc (-1) 1) n - 1/π| < δ ∧
      normalizedRootCount x {y | 1 < |y|} n < d + δ := by
  intro δ hδ
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hw.and (ht.eventually (eventually_lt_nhds hδ)))
  filter_upwards [eventually_ge_atTop (m a)] with n hn
  obtain ⟨s,hs,hn₁,hn₂⟩ := degree_in_window hm hn
  obtain ⟨hw',he⟩ := ha s hs
  obtain ⟨hl,hu⟩ := hw'.2 n hn₁ hn₂
  exact ⟨hl.trans_lt he,hu.trans_lt (by linarith)⟩

theorem preservation_from_windows {m : ℕ → ℕ} {ε x : Path} (hm : StrictMono m)
    (ht : Tendsto ε atTop (𝓝 0)) (hw : ∀ᶠ s in atTop, x ∈ window m (guardTest ε) s) :
    PreservedRoots x := by
  have hg := guard_limits hm ht hw
  have he (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop,
      1/π - δ ≤ normalizedRootCount x univ n ∧ normalizedRootCount x univ n ≤ 1/π+d+δ := by
    filter_upwards [hg (δ/2) (by positivity)] with n hn
    rw [normalizedRootCount_inner_add_exterior]
    have hl := normalizedRootCount_nonneg x {y | 1 < |y|} n
    obtain ⟨h1,h2⟩ := abs_lt.mp hn.1
    constructor <;> linarith only [h1,h2,hl,hn.2,hδ]
  constructor
  · rw [InnerConclusion, Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hg δ hδ] with n hn
    rw [Real.dist_eq]
    exact hn.1
  · have hlo : IsBoundedUnder (· ≥ ·) atTop (normalizedRootCount x univ) :=
      by
        refine ⟨0, ?_⟩
        change ∀ᶠ n in atTop, 0 ≤ normalizedRootCount x univ n
        exact Eventually.of_forall (normalizedRootCount_nonneg x univ)
    have hhi : IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount x univ) :=
      ⟨1/π+d+1,(he 1 zero_lt_one).mono fun _ h => h.2⟩
    apply KacFiniteMomentLimitSet.hasInterval_of_cluster_iff hlo hhi
      (by linarith [d_gt_mean,Real.pi_pos,show 0 < 1/π by positivity])
    intro z
    refine ⟨fun hz => ?_,cluster_from_windows hm hw z⟩
    obtain ⟨φ,hφ,hz'⟩ := hz.tendsto_subseq
    constructor
    · apply le_of_forall_pos_le_add
      intro δ hδ
      have hl := ge_of_tendsto hz' (hφ.tendsto_atTop.eventually ((he δ hδ).mono fun _ h => h.1))
      linarith
    · apply le_of_forall_pos_le_add
      intro δ hδ
      exact le_of_tendsto hz' (hφ.tendsto_atTop.eventually ((he δ hδ).mono fun _ h => h.2))

/-- Uniform tail estimate needed from Appendix C.3, in the special case of
the three-point layers. The tolerance must tend to zero while the sum of
variance increments diverges. -/
def UniformLayerEstimate : Prop :=
  ∃ h ε : Path, WeightSchedule h ∧ (∀ s, 0 < ε s) ∧
    Tendsto ε atTop (𝓝 0) ∧ UniformStep h (guardTest ε)

theorem example_three_of_uniform (hu : UniformLayerEstimate) : ExampleThree := by
  obtain ⟨h,ε,hh,_,ht,hstep⟩ := hu
  obtain ⟨L,m,hs⟩ := choose_schedule hh hstep
  obtain ⟨hz,hLaw,hSmooth⟩ := example_three_distribution hs.1
  refine ⟨h,L,hs.1,hz,hLaw,hSmooth,?_⟩
  filter_upwards [windows_ae hs (guard_local ε)] with x hx
  exact preservation_from_windows hs.2.1 ht hx

end KacChapterSeven
