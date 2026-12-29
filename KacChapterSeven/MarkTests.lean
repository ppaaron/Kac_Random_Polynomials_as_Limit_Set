import KacChapterSeven.GroupDeterministic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

structure MarkTest {ι : Type} (D : Finset ι) (p : ι → ℝ) (S : Finset ℝ) (c l : ℝ → ℝ)
    (L X H δ b Q : ℝ) (s : ℕ) : Prop where
  large : 100 ≤ L*δ
  delta : 0 < δ
  small : δ ≤ 1
  space : SpacingBudget S X H
  loss : H ≤ L*δ/100
  amps : ∀ x ∈ S, 1/2 ≤ |c x| ∧ |c x| ≤ 3
  count : (S.card:ℝ) ≤ Real.exp (L*δ/100)
  cost : (1+X)^s ≤ Real.exp (L*δ/100)
  before : ∀ i ∈ D, 0 ≤ p i
  reference : ∃ R ⊆ S, 2*D.card < R.card ∧ ∀ x ∈ R, b ≤ l x ∧ Q*x ≤ 1/8

variable {ι : Type} {D : Finset ι} {p : ι → ℝ} {S : Finset ℝ} {c l : ℝ → ℝ}
  {m : Path} {M i n s : ℕ} {L X H δ b A : ℝ} {x : Path}

theorem MarkTest.count_upper (h : MarkTest D p S c l L X H δ b (groupLength M) s)
    (hm : 0 < m i) (he : GroupRemainder (m i) L M n x A D p S c l b X s)
    (hc : ∀ E ⊆ S, E.card ≤ 2*D.card → D.card + (groupRetained S E l δ).card ≤ s) :
    realRootCount (kacPolynomial x n) (groupBand m L M i) ≤ s := by
  obtain ⟨R,hR,hc',hr⟩ := h.reference
  have hs := (Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hc')).mono hR
  obtain ⟨E,hE,hn,hb⟩ := small_removal_set h.space hs h.before h.large h.loss
  have hv := protected_reference hR hr (hn.trans_lt hc')
  have hu := hc E hE hn
  have hd : MarkBounds D p S E c l L X H δ s :=
    ⟨h.large,h.delta,h.small,h.space,h.loss,h.amps,h.count,h.cost,h.before,hb,hu⟩
  exact (group_deterministic hd hm hv he).trans hu

def BandSparse (S : Finset ℝ) (l : ℝ → ℝ) (δ : ℝ) (r : ℕ) :=
  ∀ V ⊆ S, (∀ x ∈ V, ∀ y ∈ V, l x = l y → x ≤ y+δ) → 4*V.card ≤ r

theorem sparse_retained {E : Finset ℝ} {r : ℕ} (hv : BandSparse S l δ r) :
    (groupRetained S E l δ).card ≤ E.card + r/4 := by
  let R := groupRetained S E l δ
  have he := hv (R \ E) (Finset.sdiff_subset.trans (retained_sub _ _ _ _)) (by
    intro x hx y hy hl
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
    exact retained_near hx hx' (retained_sub _ _ _ _ hy) hy' hl.symm)
  have hu : R ⊆ E ∪ (R \ E) := by
    intro i hi
    by_cases hz : i ∈ E
    · exact Finset.mem_union_left _ hz
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hz⟩)
  have hh := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  change R.card ≤ _
  omega

theorem MarkTest.sparse_upper {r : ℕ}
    (h : MarkTest D p S c l L X H δ b (groupLength M) (3*D.card+r/4))
    (hm : 0 < m i)
    (he : GroupRemainder (m i) L M n x A D p S c l b X (3*D.card+r/4))
    (hv : BandSparse S l δ r) (hr : 0 < r) (hd : 10*D.card ≤ r) :
    realRootCount (kacPolynomial x n) (groupBand m L M i) < r := by
  refine lt_of_le_of_lt (h.count_upper hm he ?_) (by omega)
  intro E _ hE
  have hu := sparse_retained (E:=E) hv
  omega

end KacChapterSeven
