import KacChapterSeven.WitnessConcentration

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open MeasureTheory.Measure

abbrev LayerIn (k : ℕ) := ↥(block k)

theorem layerIn_cluster {k i : ℕ} (hi : i ∈ block k) : clusterIndex i = k := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  rw [firstLayer] at hu
  have he := cluster_index_eq k (i-firstLayer k) (by omega)
  rwa [Nat.add_sub_of_le hl] at he

/-- Grouping independent columns into unequal blocks preserves independence.
This uses the same reindexing as the consecutive blocks of IidReflectedReset. -/
theorem column_blocks {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i) :
    iIndepFun (fun k (w : MarkColumns) (i : LayerIn k) => w i.val) (columns m) := by
  letI := columns_prob hm
  let μ := columns m
  let X := fun k (i : LayerIn k) (w : MarkColumns) => w i.val
  have hinj : Function.Injective (fun p : (k : ℕ) × LayerIn k => p.2.val) := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    change i.val = j.val at h
    have he : k = l := by rw [← layerIn_cluster i.property,h,layerIn_cluster j.property]
    subst l
    rw [show i = j from Subtype.ext h]
  have hflat : iIndepFun (fun p : (k : ℕ) × LayerIn k => X p.1 p.2) μ :=
    (columns_indep hm).precomp hinj
  have hrow (n : ℕ) : iIndepFun (X n) μ :=
    hflat.precomp (g:=fun i => ⟨n,i⟩) (fun _ _ h => by simpa using h)
  have hmeas (n : ℕ) (i : LayerIn n) : Measurable (X n i) := measurable_pi_apply _
  haveI : ∀ n i, IsProbabilityMeasure (μ.map (X n i)) :=
    fun n i => isProbabilityMeasure_map (hmeas n i).aemeasurable
  haveI : ∀ n, IsProbabilityMeasure (μ.map (fun w i => X n i w)) := fun n =>
    isProbabilityMeasure_map (measurable_pi_lambda _ (hmeas n)).aemeasurable
  let curry := MeasurableEquiv.piCurry (fun (n : ℕ) (_ : LayerIn n) => MarkPath)
  have heq : curry ∘ (fun w (p : (n : ℕ) × LayerIn n) => X p.1 p.2 w) =
      (fun w n i => X n i w) := rfl
  change iIndepFun (fun n w i => X n i w) μ
  have hflatMap := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun p : (n : ℕ) × LayerIn n => hmeas p.1 p.2)).mp hflat
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_pi_lambda _ (hmeas n)),
    ← heq, ← Measure.map_map curry.measurable
      (measurable_pi_lambda _ (fun p : (n : ℕ) × LayerIn n => hmeas p.1 p.2))]
  change map curry (μ.map (fun w (p : (n : ℕ) × LayerIn n) => X p.1 p.2 w)) = _
  rw [hflatMap]
  rw [show curry=MeasurableEquiv.piCurry (fun (n : ℕ) (_ : LayerIn n) => MarkPath) from rfl,
    infinitePi_map_piCurry (fun n i => μ.map (X n i))]
  congrm infinitePi (fun n => ?_)
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (hmeas n)).mp (hrow n)).symm

def ColumnLocal (G : ℕ → Set MarkColumns) :=
  ∀ k i, i ∈ block k → ∀ x y, (∀ j ∈ block k, x j = y j) → (x ∈ G i ↔ y ∈ G i)

def blockExtend (k : ℕ) (w : LayerIn k → MarkPath) : MarkColumns :=
  fun i => if h : i ∈ block k then w ⟨i,h⟩ else 0

theorem cluster_witness_indep {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
    {G : ℕ → Set MarkColumns} {R : ℕ → Finset ℕ} (hg : ∀ i, MeasurableSet (G i))
    (hl : ColumnLocal G) (hr : ∀ k i, i ∈ R k → i ∈ block k ∧ i+1 ∈ block k) :
    iIndepFun (fun k => clusterWitness G (R k)) (columns m) := by
  let F := fun k w => clusterWitness G (R k) (blockExtend k w)
  have hf (k : ℕ) : Measurable (F k) := by
    have he : Measurable (blockExtend k) := by
      apply measurable_pi_lambda
      intro i
      by_cases h : i ∈ block k
      · simp only [blockExtend,dif_pos h]; exact measurable_pi_apply _
      · simp only [blockExtend,dif_neg h]; exact measurable_const
    exact (Finset.measurable_sum _ (fun i _ => pairWitness_meas hg i)).comp he
  have heq : (fun k => clusterWitness G (R k)) =
      (fun k (w : MarkColumns) => F k fun i => w i.val) := by
    ext k w
    let y := blockExtend k (fun i => w i.val)
    have he (j) (hj : j ∈ block k) : w j = y j := by simp [y,blockExtend,hj]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h₁,h₂⟩ := hr k i hi
    have hp : w ∈ likeParity i (i+1) ↔ y ∈ likeParity i (i+1) := by
      simp only [likeParity,mem_union,mem_inter_iff,mem_compl_iff,parityEvent,mem_preimage,
        he i h₁,he _ h₂]
    change pairWitness G i w = pairWitness G i y
    have hA : w ∈ G i ∩ G (i+1) ↔ y ∈ G i ∩ G (i+1) :=
      and_congr (hl k i h₁ w y he) (hl k _ h₂ w y he)
    have hB : w ∈ G i ∩ G (i+1) ∩ likeParity i (i+1) ↔
        y ∈ G i ∩ G (i+1) ∩ likeParity i (i+1) := and_congr hA hp
    unfold pairWitness indicator
    split_ifs <;> first | rfl | tauto
  rw [heq]
  exact (column_blocks hm).comp F hf

end KacChapterSeven
