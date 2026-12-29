import KacLimitSet2611.GaussianCandidateCellCounts

/-! Cells whose left indices are congruent modulo 32 have separated unit
intervals when the partition increments are at least 1/16. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

def cellPartitionColor {N : ℕ} (i : Fin N) : Fin 32 :=
  ⟨i.val%32,Nat.mod_lt _ (by decide)⟩

def cellPartitionClass (N : ℕ) (c : Fin 32) : Finset (Fin N) :=
  Finset.univ.filter (fun i => cellPartitionColor i=c)

noncomputable def cellPartitionIndex (N : ℕ) (c : Fin 32) :
    Fin (cellPartitionClass N c).card ↪o Fin N :=
  (cellPartitionClass N c).orderEmbOfFin rfl

theorem cellPartitionIndex_color {N : ℕ} {c : Fin 32}
    (i : Fin (cellPartitionClass N c).card) : cellPartitionColor (cellPartitionIndex N c i)=c :=
  (Finset.mem_filter.mp ((cellPartitionClass N c).orderEmbOfFin_mem rfl i)).2

theorem one_le_sub_of_partitionColor {N : ℕ} {x : ℕ → ℝ}
    (hx : ∀ j : ℕ, 1/16 ≤ x (j+1)-x j) {c : Fin 32}
    {i j : Fin (cellPartitionClass N c).card} (hij : i < j)
    {u v : ℝ} (hu : u∈Icc (x (cellPartitionIndex N c i).val) (x (cellPartitionIndex N c i).val+1))
    (hv : v∈Icc (x (cellPartitionIndex N c j).val) (x (cellPartitionIndex N c j).val+1)) :
    1 ≤ v-u := by
  let l := (cellPartitionIndex N c i).val
  let r := (cellPartitionIndex N c j).val
  have hlr : l < r := (cellPartitionIndex N c).strictMono hij
  have hmod : l%32=r%32 := congrArg Fin.val
    ((cellPartitionIndex_color i).trans (cellPartitionIndex_color j).symm)
  have hgap : l+32 ≤ r := by omega
  have hmono : Monotone (fun t : ℕ => x t-(t:ℝ)/16) := by
    apply monotone_nat_of_le_succ
    intro k
    push_cast
    linarith only [hx k]
  have h := hmono hlr.le
  have hgap' : (l:ℝ)+32 ≤ (r:ℝ) := by exact_mod_cast hgap
  change x l ≤ u ∧ u ≤ x l+1 at hu
  change x r ≤ v ∧ v ≤ x r+1 at hv
  change x l-(l:ℝ)/16 ≤ x r-(r:ℝ)/16 at h
  linarith only [hu.2,hv.1,h,hgap']

theorem finiteCandidateCellCount_eq_sum_partitionColor {Ω : Type*} {N : ℕ}
    (E : Fin N → Set Ω) (ω : Ω) :
    finiteCandidateCellCount E ω = ∑ c : Fin 32,
      finiteCandidateCellCount (fun i => E (cellPartitionIndex N c i)) ω := by
  classical
  let S := Finset.univ.filter (fun j : Fin N => ω∈E j)
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := cellPartitionColor) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro c _
  let v := cellPartitionIndex N c
  let U := Finset.univ.filter (fun i => ω∈E (v i))
  have he : U.map v.toEmbedding = S.filter (fun j => cellPartitionColor j=c) := by
    ext j
    simp only [U,S,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,cellPartitionIndex_color i⟩
    · rintro ⟨hj,hc⟩
      have hj' : j∈(cellPartitionClass N c : Set (Fin N)) := by
        simpa only [cellPartitionClass,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] using hc
      have hr : j∈Set.range v := by
        change j∈Set.range ((cellPartitionClass N c).orderEmbOfFin rfl)
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨i,hi⟩ := hr
      exact ⟨i,hi ▸ hj,hi⟩
  change (S.filter _).card = U.card
  rw [←he,Finset.card_map]

theorem finiteCandidateCellCount_union_le {Ω : Type*} {N : ℕ}
    (E F : Fin N → Set Ω) (ω : Ω) :
    finiteCandidateCellCount (fun j => E j ∪ F j) ω ≤
      finiteCandidateCellCount E ω + finiteCandidateCellCount F ω := by
  classical
  unfold finiteCandidateCellCount
  refine (Finset.card_le_card (t := (Finset.univ.filter (fun j => ω∈E j)) ∪
    (Finset.univ.filter (fun j => ω∈F j))) ?_).trans (Finset.card_union_le _ _)
  intro j hj
  simpa only [Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and,Set.mem_union] using hj

theorem measurable_finiteCandidateCellCount {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : Fin N → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    Measurable (finiteCandidateCellCount E) := by
  classical
  have he : finiteCandidateCellCount E = fun ω =>
      ∑ i : Fin N, (E i).indicator (fun _ => (1:ℕ)) ω := by
    funext ω
    simp only [finiteCandidateCellCount,Finset.card_eq_sum_ones,Finset.sum_filter,Set.indicator_apply]
  rw [he]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hE i))

end KacLimitSet2611
