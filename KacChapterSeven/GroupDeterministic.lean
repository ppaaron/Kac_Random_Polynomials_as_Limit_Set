import KacChapterSeven.GroupReference

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def GroupRemainder {ι : Type} (m L : ℝ) (M n : ℕ) (x : Path) (A : ℝ)
    (D : Finset ι) (p : ι → ℝ) (S : Finset ℝ) (c l : ℝ → ℝ) (b X : ℝ) (s : ℕ) :=
  ∀ (U : Finset ℝ) (q : ℝ → ℝ), D.card + U.card ≤ s → (∀ j ∈ U, q j ∈ Icc 0 X) →
    ∀ z ∈ Icc 1 (groupLength M),
    |groupEval m L (filterPath m U q (filterPath m D p x)) n z / A -
      ∑ y ∈ S, weightedMark D p U q L z c l y| ≤ Real.exp (L*(b-1/2))

variable {ι : Type} {D : Finset ι} {p : ι → ℝ} {S E U : Finset ℝ}
  {c l q : ℝ → ℝ} {L X H δ σ z : ℝ} {s : ℕ}

theorem group_deterministic (h : MarkBounds D p S E c l L X H δ s)
    {m : Path} {M i n : ℕ} {b A : ℝ} {x : Path}
    (hm : 0 < m i) (hr : hasReference S E l b (groupLength M))
    (he : GroupRemainder (m i) L M n x A D p S c l b X s) :
    realRootCount (kacPolynomial x n) (groupBand m L M i) ≤
      D.card + (groupRetained S E l δ).card := by
  have ht := retained_sub S E l δ
  obtain ⟨U,q,σ,ha⟩ := align_group (groupRetained S E l δ)
    (fun y hy => (h.space.2.2.1 _ (ht hy)).1) (filteredAmp D p c)
  have hu := Nat.add_le_add_left (Finset.card_le_card ha.1) D.card
  refine le_trans (group_rolle hm h.positive x D p U q ?_) hu
  have hv : ∀ j ∈ U, q j ∈ Icc 0 X := by
    intro j hj
    have hs := h.space.2.2.1 _ (ht (ha.1 hj))
    obtain ⟨y,hy,_,hq,_⟩ := ha.2.1 j hj
    have hs' := h.space.2.2.1 _ (ht hy)
    rw [hq]
    constructor <;> linarith [hs.1,hs.2,hs'.1,hs'.2]
  intro z hz he'
  have hh := dominant_group h ha hr hz (he U q (hu.trans h.capacity) hv z hz)
  exact hh (by rw [he',zero_div])

theorem small_removal_set (h : SpacingBudget S X H) (hs : S.Nonempty)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hδ : 100 ≤ L*δ) (hl : H ≤ L*δ/100) :
    ∃ E ⊆ S, E.card ≤ 2*D.card ∧
      ∀ x ∈ S, x ∉ E → Real.exp (-(L*δ/8)) ≤ |groupWeight D p x| := by
  have hd : 0 < L*δ/8 := by linarith
  obtain ⟨E,he,hc,hb⟩ := safe_removals h hs hp hd
  refine ⟨E,he,?_,hb⟩
  have hh : (D.card:ℝ)*H/(L*δ/8) ≤ D.card :=
    (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  exact_mod_cast (show (E.card:ℝ) ≤ 2*D.card by linarith)

theorem protected_reference {b Q : ℝ} {A : Finset ℝ} (hs : A ⊆ S)
    (hh : ∀ x ∈ A, b ≤ l x ∧ Q*x ≤ 1/8) (he : E.card < A.card) :
    hasReference S E l b Q := by
  obtain ⟨x,hx,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  exact ⟨x,hs hx,hn,hh x hx⟩

end KacChapterSeven
