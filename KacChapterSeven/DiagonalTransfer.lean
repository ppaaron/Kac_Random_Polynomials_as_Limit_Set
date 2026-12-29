import KacChapterSeven.CoupledPaths

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def window (m : ℕ → ℕ) (A : Test) (s : ℕ) : Set Path :=
  {x | x ∈ hit s (m s) (m (s+1)) ∧ ∀ n : ℕ, m s ≤ n → n < m (s+1) → x ∈ A s n}

theorem window_meas (m : ℕ → ℕ) {A : Test} (ha : LocalTest A) (s : ℕ) :
    MeasurableSet (window m A s) := by
  simp only [window,setOf_and,setOf_forall]
  refine (measurable_hit _ _ _).inter (MeasurableSet.iInter fun n => ?_)
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ha.1 s n

theorem window_eventually_meas (m : ℕ → ℕ) {A : Test} (ha : LocalTest A) :
    MeasurableSet {x | ∀ᶠ s in atTop, x ∈ window m A s} := by
  simp only [eventually_atTop, setOf_exists, setOf_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun _ => window_meas m ha s

theorem windows_ae {h L : Path} {m : ℕ → ℕ} {A : Test}
    (hs : MeetsSchedule h L m A) (ha : LocalTest A) :
    ∀ᵐ x ∂iidCoefficientMeasure (sparseLaw h L), ∀ᶠ s in atTop, x ∈ window m A s := by
  letI := sample_probability hs.1
  let P := sampleLaw h L
  let E := fun s => stagePath s ⁻¹' (hit s (m s) (m (s+1)))ᶜ
  let F := fun s => stagePath (s+1) ⁻¹' failures A (s+1) (m (s+1))
  have he : Summable fun s => P.real (E s) := by
    refine budget_summable.of_nonneg_of_le (fun _ => measureReal_nonneg) fun s => ?_
    exact ((stage_preserving hs.1 s).measureReal_preimage
      (measurable_hit s _ _).compl.nullMeasurableSet).le.trans (hs.2.2 s).2.1
  have hf : Summable fun s => P.real (F s) := by
    refine budget_summable.of_nonneg_of_le (fun _ => measureReal_nonneg) fun s => ?_
    exact ((stage_preserving hs.1 (s+1)).measureReal_preimage
      (failures_meas ha _ _).nullMeasurableSet).le.trans (hs.2.2 s).2.2
  rw [← (final_preserving hs.1).map_eq, ae_map_iff
    (final_preserving hs.1).measurable.aemeasurable (window_eventually_meas m ha)]
  filter_upwards [schedule_agreement hs, ae_eventually_notMem_of_summable_measureReal he,
    ae_eventually_notMem_of_summable_measureReal hf] with w hw he' hf'
  obtain ⟨a,hfa⟩ := eventually_atTop.mp hf'
  filter_upwards [hw, he', eventually_gt_atTop a] with s hws hes hsa
  have hgood : stagePath s w ∉ failures A s (m s) := by
    cases s with
    | zero => omega
    | succ i => exact hfa i (by omega)
  have hhit : stagePath s w ∈ hit s (m s) (m (s+1)) := not_not.mp hes
  obtain ⟨n,hn,hn',hx⟩ := hhit
  constructor
  · refine ⟨n,hn,hn',?_⟩
    rw [count_eq_prefix (fun j hj => hws j (hj.trans hn'.le)) univ]
    exact hx
  · intro k hk hk'
    rw [ha.2 s k _ _ (fun j hj => hws j (hj.trans hk'.le))]
    exact not_not.mp fun hnot => hgood ⟨k,hk,hnot⟩

theorem cluster_from_windows {m : ℕ → ℕ} {A : Test} {x : Path} (hm : StrictMono m)
    (hw : ∀ᶠ s in atTop, x ∈ window m A s) (z : ℝ) (hz : z ∈ Icc (1/π) (1/π+d)) :
    MapClusterPt z atTop (normalizedRootCount x univ) := by
  have hd : 0 < d := lt_trans (by positivity) d_gt_mean
  have hcl := KacFiniteMomentLimitSet.mem_closure_rational_open_interval
    (show 1/π < 1/π+d by linarith) hz
  refine (closure_minimal ?_ isClosed_setOf_clusterPt) hcl
  rintro _ ⟨q,rfl,hq,hq'⟩
  apply mapClusterPt_iff_frequently.mpr
  intro U hU
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  apply frequently_atTop.mpr
  intro N
  obtain ⟨s,hqeq,hs,he,hN⟩ := ((target_repeats q ⟨hq.le,hq'.le⟩).and_eventually
    (hw.and ((budget_summable.tendsto_atTop_zero.eventually (eventually_lt_nhds hε)).and
      (hm.tendsto_atTop.eventually (eventually_ge_atTop N))))).exists
  obtain ⟨n,hn,_,hh⟩ := hs.1
  refine ⟨n,hN.trans hn,hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, ← hqeq]
  exact hh.trans he

def CoversInterval (x : Path) : Prop :=
  ∀ z ∈ Icc (1/π) (1/π+d), ∃ φ : ℕ → ℕ,
    StrictMono φ ∧ Tendsto (normalizedRootCount x univ ∘ φ) atTop (𝓝 z)

/-- Without appealing to Lemma C.2 this direction is already unconditional:
all prescribed limits occur for one infinite-variance law. -/
theorem all_targets_occur {h : Path} (hh : WeightSchedule h) :
    ∃ L, SparseParameters h L ∧ HeavyLaw (sparseLaw h L) ∧ SmoothSymmetric (sparseLaw h L) ∧
      ∀ᵐ x ∂iidCoefficientMeasure (sparseLaw h L), CoversInterval x := by
  let A : Test := fun _ _ => univ
  have ha : LocalTest A := ⟨fun _ _ => MeasurableSet.univ, fun _ _ _ _ _ => Iff.rfl⟩
  have hu : UniformStep h A := by
    intro L _ s
    refine ⟨0, fun M _ _ => ?_⟩
    simp [failures,A,(budget_pos s).le]
  obtain ⟨L,m,hs⟩ := choose_schedule hh hu
  refine ⟨L,hs.1,sparse_heavy hs.1,sparse_smooth_symmetric hs.1,?_⟩
  filter_upwards [windows_ae hs ha] with x hx
  exact fun z hz => (cluster_from_windows hs.2.1 hx z hz).tendsto_subseq

theorem sparse_all_targets_exist :
    ∃ h L, SparseParameters h L ∧ HeavyLaw (sparseLaw h L) ∧ SmoothSymmetric (sparseLaw h L) ∧
      ∀ᵐ x ∂iidCoefficientMeasure (sparseLaw h L), CoversInterval x := by
  exact ⟨fun _ => 1, all_targets_occur
    ⟨fun _ => ⟨zero_lt_one,le_rfl⟩, by simpa using (tendsto_natCast_atTop_atTop (R := ℝ))⟩⟩

end KacChapterSeven
