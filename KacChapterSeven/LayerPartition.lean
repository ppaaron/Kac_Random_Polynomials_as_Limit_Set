import KacChapterSeven.LayerEvent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem LayerEvent.partition {μ : Measure GapWorld} [IsProbabilityMeasure μ]
    {u v : ℕ} {c : ℝ} {ι : Type} (S : Finset ι) (G E : ι → Set GapWorld) (hc : 0 ≤ c)
    (hd : (↑S : Set ι).PairwiseDisjoint G) (hg : ∀ i ∈ S, MeasurableSet (G i))
    (hs : ∀ i ∈ S, AfterStable v (G i))
    (he : ∀ i ∈ S, LayerEvent (μ.restrict (G i)) u v (E i) c) :
    LayerEvent μ u v (⋃ i ∈ S, G i ∩ E i) c := by
  refine ⟨MeasurableSet.biUnion S.countable_toSet
    (fun i hi => (hg i hi).inter (he i hi).meas),hc,AfterStable.biUnion
    (fun i hi => (hs i hi).inter (he i hi).stable),?_⟩
  intro A ha hf
  simp only [inter_iUnion]
  have h (i) (hi : i ∈ S) : μ.real (A ∩ (G i ∩ E i)) ≤ c*μ.real (A ∩ G i) := by
    have hh := (he i hi).bound A ha hf
    rw [measureReal_restrict_apply (ha.inter (he i hi).meas),measureReal_restrict_apply ha,
      inter_assoc,inter_comm (E i)] at hh
    exact hh
  have hd' : (↑S : Set ι).PairwiseDisjoint (fun i => A ∩ G i) := by
    intro i hi j hj hij
    exact (hd hi hj hij).mono inter_subset_right inter_subset_right
  refine (measureReal_biUnion_finset_le S _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [←Finset.mul_sum,←measureReal_biUnion_finset hd' (fun i hi => ha.inter (hg i hi))]
  apply mul_le_mul_of_nonneg_left _ hc
  exact measureReal_mono (iUnion₂_subset fun i _ => inter_subset_left)

theorem LayerEvent.joint {μ : Measure GapWorld} [IsProbabilityMeasure μ]
    {ι : Type} (S : Finset ι) (u v : ι → ℕ) (E : ι → Set GapWorld) (c : ι → ℝ)
    (he : ∀ i ∈ S, LayerEvent μ (u i) (v i) (E i) (c i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i ≤ u j → v i ≤ u j) :
    μ.real (⋂ i ∈ S, E i) ≤ ∏ i ∈ S, c i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hn|hn
    · simp [hn]
    obtain ⟨i,hi,hm⟩ := S.exists_max_image u hn
    have hu := Finset.erase_subset i S
    have ha : MeasurableSet (⋂ j ∈ S.erase i, E j) :=
      MeasurableSet.biInter (S.erase i).countable_toSet (fun _ hj => (he _ (hu hj)).meas)
    have hf : AfterStable (u i) (⋂ j ∈ S.erase i, E j) := by
      intro k hk z t
      simp only [mem_iInter]
      exact forall_congr' fun j => forall_congr' fun hj => (he j (hu hj)).stable k
        ((hs j (hu hj) i hi (Finset.mem_erase.mp hj).1 (hm j (hu hj))).trans hk) z t
    have hr := ih (S.erase i) (Finset.erase_ssubset hi) (fun _ hj => he _ (hu hj))
      (fun _ hj _ hk => hs _ (hu hj) _ (hu hk))
    have hd := (he i hi).bound _ ha hf
    rw [←Finset.mul_prod_erase _ _ hi]
    refine le_trans (measureReal_mono ?_) (hd.trans
      (mul_le_mul_of_nonneg_left hr (he i hi).nn))
    intro z hz
    exact ⟨mem_iInter₂.mpr (fun j hj => mem_iInter₂.mp hz j (hu hj)),mem_iInter₂.mp hz i hi⟩

end KacChapterSeven
