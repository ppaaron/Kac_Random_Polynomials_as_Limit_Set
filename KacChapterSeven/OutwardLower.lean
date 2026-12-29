import KacChapterSeven.OutwardWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

theorem combine_halves {u : Path} {n : ℕ} {ε : ℝ}
    (he : realRootCount (kacPolynomial u n) {y | 1 < |y|} = 0)
    (hp : normalizedRootCount u (Icc 0 1) n ≤ ε/2)
    (hn : normalizedRootCount u (Icc (-1) 0) n ≤ 1/(2*π) + ε/2) :
    normalizedRootCount u univ n ≤ 1/(2*π) + ε := by
  let P := kacPolynomial u n
  have hs : (univ : Set ℝ) ⊆ (Icc (-1:ℝ) 0 ∪ Icc 0 1) ∪ {y | 1 < |y|} := by
    intro x _
    by_cases h : 1 < |x|
    · exact Or.inr h
    left
    have hv := abs_le.mp (le_of_not_gt h)
    rcases le_total x 0 with h'|h'
    · exact Or.inl ⟨hv.1,h'⟩
    · exact Or.inr ⟨h',hv.2⟩
  have hc := (realRootCount_mono P hs).trans ((realRootCount_union_le _ _ _).trans
    (Nat.add_le_add (realRootCount_union_le _ _ _) he.le))
  rw [Nat.add_zero] at hc
  have hh := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
    (Real.log_natCast_nonneg n)
  rw [Nat.cast_add,add_div] at hh
  unfold normalizedRootCount
  exact hh.trans ((add_le_add hn hp).trans_eq (by ring))

theorem lowerTrial_subset {r k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : height k ≤ ((trials k / 2 : ℕ):ℝ)) :
    lowerTrial r k ⊆ downWindow (↑(r + trials k / 2) : ℝ) ε ∪
      (positiveFailure (ε/2) k ∪ negatives (ε/2) r k) := by
  rintro x ⟨⟨h₁,h₂⟩,h₃⟩
  obtain ⟨l,hm,hs,hh,he⟩ := lateTrial_witness hk h₁ h₂ h₃
  let m := r + (trials k / 2 + l.val)
  by_cases hp : ε/2 < normalizedRootCount x (Icc 0 1) m
  · exact Or.inr (Or.inl ⟨m,hm,hs,hp⟩)
  by_cases hn : 1/(2*π) + ε/2 < normalizedRootCount x (Icc (-1) 0) m
  · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l,hs,hh,hn⟩))
  refine Or.inl ⟨m,Nat.cast_le.mpr (by unfold m; omega),?_,he,by linarith,
    combine_halves he (le_of_not_gt hp) (le_of_not_gt hn)⟩
  exact_mod_cast (show m ≤ 2*(r+trials k/2) by unfold m; omega)

theorem outward_lower_of_negative (h : NegativeHalfEstimate) : LowerWindowEstimate := by
  letI := outP_probability
  intro ε hε
  have ht := success_positive
  refine ⟨success/32,by positivity,?_⟩
  intro S B hb
  let A : Set Path := cylinder S B
  let r := S.sup id + 1
  refine frequently_atTop.mpr fun N => ?_
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := outP) (s := A)) with hA|hA
  · refine ⟨N,le_rfl,?_⟩
    unfold A at hA
    rw [← hA,mul_zero]
    exact measureReal_nonneg
  let δ := success/64 * outP.real A
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hl,hs,hp,hn,hN⟩ := ((lowerTrial_prob hb).and (lateTrial_size.and
    ((positiveFailure_small (half_pos hε) hd).and
      ((negatives_small h (half_pos hε) hd r).and
        (height_tendsto.eventually (eventually_ge_atTop N)))))).exists
  let K := ((r + trials k/2 : ℕ):ℝ)
  refine ⟨K,hN.trans (hs.1.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))),?_⟩
  let E := positiveFailure (ε/2) k ∪ negatives (ε/2) r k
  have hsub : A ∩ lowerTrial r k ⊆ (A ∩ downWindow K ε) ∪ E := by
    intro u hu
    rcases lowerTrial_subset hε hs.1 hu.2 with hw|hw
    · exact Or.inl ⟨hu.1,hw⟩
    · exact Or.inr hw
  have htotal := (measureReal_mono (μ := outP) hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_union_le _ _).trans (add_le_add hp hn))))
  change success/8/2 * outP.real A ≤ outP.real (A ∩ lowerTrial r k) at hl
  change success/32 * outP.real A ≤ outP.real (A ∩ downWindow K ε)
  unfold δ at htotal
  linarith only [htotal,hl]

theorem example_one_of_negative_and_upper (h : NegativeHalfEstimate) (g : UpperWindowEstimate) :
    ExampleOne := example_one_of_windows (outward_lower_of_negative h) g

end KacChapterSeven
