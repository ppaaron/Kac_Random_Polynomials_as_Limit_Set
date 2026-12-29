import KacChapterSeven.GapGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem flip_root_bound {P : Polynomial ℝ} {S : Finset ℕ} {w : Path} {a p q x y : ℝ}
    (hb : BandSigns P S w a p q) (hx : |x| ∈ Icc p q) (hy : |y| ∈ Icc p q) (hlt : x < y) :
    flips S x y a w ≤ (realRootCount P (Ioo (Real.tanh x) (Real.tanh y)) : ℝ) := by
  by_cases hw : w ∈ flipZone S x y a
  · rw [flips,indicator_of_mem hw]
    have hr := flip_has_root (P := P) (real_tanh_strictMono hlt)
      (margin_flip hw (hb _ hx hw.2.1) (hb _ hy hw.2.2))
    exact_mod_cast hr
  · rw [flips,indicator_of_notMem hw]
    exact Nat.cast_nonneg _

theorem cell_root_bound {P : Polynomial ℝ} {S : Finset ℕ} {w : Path} {a p q x y : ℝ}
    (hb : BandSigns P S w a p q) (hp : 0 < p)
    (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hlt : x < y) :
    flips S x y a w + flips S (-x) (-y) a w ≤
      (realRootCount P {z : ℝ | |z| ∈ Ioo (Real.tanh x) (Real.tanh y)}:ℝ) := by
  have hu : 0 < x := hp.trans_le hx.1
  have hv : 0 < y := hu.trans hlt
  have h₁ := flip_root_bound hb (by rw [abs_of_pos hu]; exact hx)
    (by rw [abs_of_pos hv]; exact hy) hlt
  have h₂ := flip_root_bound hb (by rw [abs_neg,abs_of_pos hv]; exact hy)
    (by rw [abs_neg,abs_of_pos hu]; exact hx) (neg_lt_neg hlt)
  rw [Real.tanh_neg,Real.tanh_neg,flips_symm] at h₂
  apply (add_le_add h₁ h₂).trans
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  have ht : 0 < Real.tanh x := by simpa using real_tanh_strictMono hu
  apply count_disjoint_lower
  · intro t h
    change |t| ∈ Ioo (Real.tanh x) (Real.tanh y)
    rw [abs_of_pos (ht.trans h.1)]
    exact h
  · intro t h
    change |t| ∈ Ioo (Real.tanh x) (Real.tanh y)
    rw [abs_of_neg (h.2.trans (neg_neg_of_pos ht))]
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · exact disjoint_left.mpr fun _ h g => by linarith [h.1,g.2]

theorem tally_roots {P : Polynomial ℝ} {S : Finset ℕ} {w : Path} {a p q : ℝ}
    {m t : Path} {k J : ℕ} (hb : BandSigns P S w a p q) (hp : 0 < p)
    (hs : ∀ j ≤ J, t j ∈ Icc p q) (ht : StrictMono t)
    (hg : ∀ u ∈ Icc p q, Real.tanh u ∈ Icc (gapLow m k) (gapHigh m k)) :
    bothSides S a t J w ≤ (realRootCount P (gapAnnulus m k):ℝ) := by
  let y (j : ℕ) := Real.tanh (t j)
  let A (j : ℕ) := {z : ℝ | |z| ∈ Ioo (y j) (y (j+1))}
  have hsub (j : ℕ) (hj : j ∈ Finset.range J) : A j ⊆ gapAnnulus m k := by
    have he := Finset.mem_range.mp hj
    exact fun z hz => ⟨(hg _ (hs j he.le)).1.trans_lt hz.1,hz.2.trans_le (hg _ (hs _ he)).2⟩
  have hmo : StrictMono y := real_tanh_strictMono.comp ht
  have hsep (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) :=
    disjoint_left.mpr fun _ hi hj => (hi.2.trans_le (hmo.monotone hij)).not_ge hj.1.le
  have hd : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hsep _ _ h
    · exact (hsep _ _ h).symm
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (count_many_lower (P := P) hsub hd)
  rw [Nat.cast_sum] at hc
  rw [bothSides,tally,tally,← Finset.sum_add_distrib]
  apply le_trans _ hc
  apply Finset.sum_le_sum
  intro j hj
  have he := Finset.mem_range.mp hj
  exact cell_root_bound hb hp (hs j he.le) (hs (j+1) he) (ht (Nat.lt_succ_self j))

end KacChapterSeven
