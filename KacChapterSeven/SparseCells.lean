import KacChapterSeven.CrowdPacking

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def sparseCells (X δ : ℝ) := Finset.range (⌊X/δ⌋₊+1)

def sparseLeft (δ : ℝ) (k : ℕ) := (k:ℝ)*δ-δ
def sparseRight (δ : ℝ) (k : ℕ) := (k:ℝ)*δ+2*δ

def meshWindow (w δ : ℝ) (J : Finset ℕ) :=
  J.biUnion (fun k => degreeWindow w (sparseLeft δ k) (sparseRight δ k))

theorem sparse_cell {δ X x : ℝ} (hd : 0 < δ) (hx : x ∈ Icc 0 X) :
    ∃ k ∈ sparseCells X δ, ∀ y : ℝ, x ≤ y+δ → y ≤ x+δ →
      y ∈ Icc (sparseLeft δ k) (sparseRight δ k) := by
  have ht := Nat.floor_le (div_nonneg hx.1 hd.le)
  have hu := Nat.lt_floor_add_one (x/δ)
  have hl := (le_div_iff₀ hd).mp ht
  have hr := (div_lt_iff₀ hd).mp hu
  refine ⟨⌊x/δ⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hd.le))),?_⟩
  intro y h h'
  unfold sparseLeft sparseRight
  constructor <;> linarith

theorem mesh_cover {δ X : ℝ} (hd : 0 < δ) {V : Finset ℝ} {l : ℝ → ℝ}
    (hv : ∀ x ∈ V, x ∈ Icc 0 X)
    (hl : ∀ x ∈ V, ∀ y ∈ V, l x = l y → x ≤ y+δ) :
    ∃ J ⊆ sparseCells X δ, J.card ≤ (V.image l).card ∧
      ∀ x ∈ V, ∃ k ∈ J, x ∈ Icc (sparseLeft δ k) (sparseRight δ k) := by
  classical
  have h (a) (ha : a ∈ V.image l) :
      ∃ k ∈ sparseCells X δ, ∀ y ∈ V, l y = a →
        y ∈ Icc (sparseLeft δ k) (sparseRight δ k) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k,hk,hu⟩ := sparse_cell hd (hv x hx)
    exact ⟨k,hk,fun y hy he => hu y (hl x hx y hy he.symm) (hl y hy x hx he)⟩
  choose! f hf hg using h
  refine ⟨(V.image l).image f,Finset.image_subset_iff.mpr hf,Finset.card_image_le,?_⟩
  intro x hx
  have ha := Finset.mem_image_of_mem l hx
  exact ⟨f (l x),Finset.mem_image_of_mem _ ha,hg _ ha _ hx rfl⟩

theorem meshWindow_card {w δ : ℝ} (hw : 0 < w) (hd : 0 < δ) (J : Finset ℕ) :
    ((meshWindow w δ J).card:ℝ) ≤ J.card*(w*(3*δ)+1) := by
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum (g:=fun _ => w*(3*δ)+1) ?_).trans_eq (by simp [mul_add])
  intro k _
  have ht : sparseLeft δ k ≤ sparseRight δ k := by unfold sparseLeft sparseRight; linarith
  have hb : 0 ≤ sparseRight δ k := by unfold sparseRight; positivity
  exact (degreeWindow_upper hw ht hb).trans_eq (by unfold sparseLeft sparseRight; ring)

end KacChapterSeven
