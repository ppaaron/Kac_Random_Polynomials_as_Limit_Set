import KacChapterSeven.PeakJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def BandWitness (m L : ℝ) (x : Path) (n d : ℕ) (a b : ℝ) :=
  ∃ Z : Finset ℝ, Z.card = d ∧ (∀ t ∈ Z, t ∈ Icc a b) ∧
    ∀ t ∈ Z, groupEval m L x n t = 0

variable {m L a b : ℝ} {n d : ℕ} {x : Path}

theorem orderedZeros.band (hm : 0 < m) (hL : 0 < L)
    (h : orderedZeros x n d (L*a/m) (L*b/m)) : BandWitness m L x n d a b := by
  obtain ⟨v,hv,hi,hz⟩ := h
  let w (j) := m*v j/L
  have hw : StrictMono w := fun _ _ h => div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (hv h) hm) hL
  refine ⟨Finset.univ.image w,by rw [Finset.card_image_of_injective _ hw.injective]; simp,?_,?_⟩
  · intro t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hl,hr⟩ := hi j
    rw [div_le_iff₀ hm] at hl
    rw [le_div_iff₀ hm] at hr
    rw [mem_Icc,show w j = m*v j/L from rfl,le_div_iff₀ hL,div_le_iff₀ hL]
    constructor <;> linarith
  intro t ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  exact (groupEval_eq m L x n _ hm hL).trans (hz j)

theorem BandWitness.ordered (hm : 0 < m) (hL : 0 < L)
    (h : BandWitness m L x n d a b) : orderedZeros x n d (L*a/m) (L*b/m) := by
  obtain ⟨Z,hc,hi,hz⟩ := h
  let v := Z.orderEmbOfFin hc
  have hv (j : Fin d) : v j ∈ Z := Z.orderEmbOfFin_mem hc j
  refine ⟨fun j => L*v j/m,fun _ _ h => div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (v.strictMono h) hL) hm,?_,?_⟩
  · intro j
    obtain ⟨hl,hr⟩ := hi _ (hv j)
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hL.le) hm.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hL.le) hm.le⟩
  intro j
  rw [←groupEval_eq m L x n _ hm hL,show m*(L*v j/m)/L = v j by field_simp]
  exact hz _ (hv j)

theorem BandWitness.remove {ι : Type} (hm : 0 < m) (hL : 0 < L)
    (h : BandWitness m L x n d a b) (S : Finset ι) (p : ι → ℝ) (hc : S.card ≤ d) :
    BandWitness m L (filterPath m S p x) n (d-S.card) a b :=
  orderedZeros.band hm hL (filtered_zeros S p hm (h.ordered hm hL) hc)

theorem BandWitness.truncate (h : BandWitness m L x n d a b) {k : ℕ} (hk : k ≤ d) :
    BandWitness m L x n k a b := by
  obtain ⟨Z,rfl,hi,hz⟩ := h
  obtain ⟨U,hu,he⟩ := Finset.exists_subset_card_eq hk
  exact ⟨U,he,fun _ ht => hi _ (hu ht),fun _ ht => hz _ (hu ht)⟩

end KacChapterSeven
