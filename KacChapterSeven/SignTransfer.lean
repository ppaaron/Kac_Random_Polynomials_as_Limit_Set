import KacChapterSeven.OrdinarySigns

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def SignSamples (P : Polynomial ℝ) (b y : Path) (G : ℕ → Set MarkColumns)
    (w : MarkColumns) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, w ∈ G i ∩ G (i+1) → 0 < y i ∧ y i < y (i+1) ∧ y (i+1) ≤ 1 ∧
    PreservesSign P b y w i ∧ PreservesSign P b y w (i+1)) ∧
  ∀ i ∈ S, w ∈ G i ∩ G (i+1) → ∀ j ∈ S, w ∈ G j ∩ G (j+1) → i < j → y (i+1) ≤ y j

def unmarkedRegion (G : ℕ → Set MarkColumns) (w : MarkColumns)
    (y : Path) (S : Finset ℕ) :=
  Icc (-1:ℝ) 1 \ ⋃ i ∈ S, activeAnnulus G w y i

theorem samples_count {P : Polynomial ℝ} {b y : Path} {G : ℕ → Set MarkColumns}
    {w : MarkColumns} {S : Finset ℕ} (hs : SignSamples P b y G w S)
    (ha : ∀ i ∈ S, b i * b (i+1) < 0) :
    (∑ i ∈ S, pairWitness G i w) + (realRootCount P (unmarkedRegion G w y S) : ℝ) ≤
      (realRootCount P (Icc (-1) 1) : ℝ) := by
  let A := activeAnnulus G w y
  let B := ⋃ i ∈ S, A i
  have hsub : B ⊆ Icc (-1:ℝ) 1 := by
    intro t ht
    obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp ht
    exact abs_le.mp (hw.2.2.le.trans (hs.1 i hi hw.1).2.2.1)
  have hdis (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
      Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro t ht ht'
    exact not_lt_of_ge (hs.2 i hi ht.1 j hj ht'.1 hij) (ht'.2.1.trans ht.2.2)
  have hd : (↑S : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hdis i j hi hj h
    · exact (hdis j i hj hi h).symm
  have hc := count_many_lower (P := P) (D := B)
    (fun i hi _ ht => mem_iUnion₂.mpr ⟨i,hi,ht⟩) hd
  have htotal := count_disjoint_lower (P := P) hsub (B := unmarkedRegion G w y S)
    diff_subset (disjoint_left.mpr fun _ hx hy => hy.2 hx)
  have hpair (i : ℕ) (hi : i ∈ S) : pairWitness G i w ≤ (realRootCount P (A i) : ℝ) := by
    apply count_active
    intro hg
    obtain ⟨hp,hl,_,ha',hb'⟩ := hs.1 i hi hg
    exact ⟨hp,hl,flip_of_preserves (ha i hi) ha' hb'⟩
  apply (add_le_add (Finset.sum_le_sum hpair) le_rfl).trans
  exact_mod_cast (Nat.add_le_add hc le_rfl).trans htotal

theorem ordinary_and_gap {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    {d v : ℕ} {P : Polynomial ℝ} {G : ℕ → Set MarkColumns} {w : MarkColumns}
    {y : Path} (hs : SignSamples P b y G w (retainedPairs L d v)) :
    witnesses L G d v w +
      (realRootCount P (unmarkedRegion G w y (retainedPairs L d v)) : ℝ) ≤
        (realRootCount P (Icc (-1) 1) : ℝ) := by
  rw [witnesses_eq_sum]
  exact samples_count hs (fun _ hi => pair_alternates hp hL hi)

end KacChapterSeven
