import KacLimitSet2611.GaussianSignGrid

/-! A fixed grid gives the exact count whenever its cells contain at most
one zero each and the zeros are simple. -/
open MeasureTheory Set Filter
open scoped BigOperators

namespace KacLimitSet2611

theorem gaussianGridSignCount_eq_zeroCount_of_cell_le_one {a b : ℝ} (hab : a ≤ b)
    (m : ℕ) (ω : ℕ → ℝ)
    (hne : ∀ j, gaussianRegularProcess (gaussianGridPoint a b m j) ω ≠ 0)
    (hsimple : ∀ t, gaussianRegularProcess t ω = 0 →
      deriv (fun u => gaussianRegularProcess u ω) t ≠ 0)
    (hcell : ∀ j < m+1, gaussianIntervalZeroCount (gaussianGridPoint a b m j)
      (gaussianGridPoint a b m (j+1)) ω ≤ 1) :
    gaussianGridSignCount a b m ω = gaussianIntervalZeroCount a b ω := by
  have hs := gaussianIntervalZeroCount_gridSum hab m ω hne (m+1)
  rw [gaussianGridPoint_last] at hs
  rw [hs, gaussianGridSignCount]
  apply Finset.sum_congr rfl
  intro j hj
  let l := gaussianGridPoint a b m j
  let r := gaussianGridPoint a b m (j+1)
  let f := fun t => gaussianRegularProcess t ω
  let S := {t | t ∈ Icc l r ∧ f t = 0}
  letI : Finite S := gaussianIntervalZeroCount_finite l r ω
  have hsub : S.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp
    (hcell j (Finset.mem_range.mp hj))
  change (if f l*f r < 0 then 1 else 0) = S.ncard
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hS : S = {x} := Set.Subset.antisymm
      (fun t ht => mem_singleton_iff.mpr (hsub ht hx)) (singleton_subset_iff.mpr hx)
    have hxo : x ∈ Ioo l r := by
      refine ⟨lt_of_le_of_ne hx.1.1 ?_,lt_of_le_of_ne hx.1.2 ?_⟩
      · intro he
        apply hne j
        change f l = 0
        rw [he]
        exact hx.2
      · intro he
        apply hne (j+1)
        change f r = 0
        rw [← he]
        exact hx.2
    have hneg := endpoint_mul_neg_of_unique_simple_zero
      (gaussianRegularProcess_continuous ω) hxo hx.2 (hsimple x hx.2)
      (fun t ht hz => hsub ⟨ht,hz⟩ hx)
    rw [if_pos (show f l*f r < 0 from hneg), hS, ncard_singleton]
  · have hno : ¬ f l*f r < 0 := by
      intro hn
      have hlr := gaussianGridPoint_mono hab m (Nat.le_succ j)
      obtain ⟨t,ht,hz⟩ := exists_zero_Icc_of_endpoint_mul_neg hlr
        (gaussianRegularProcess_continuous ω).continuousOn hn
      exact h ⟨t,ht,hz⟩
    rw [if_neg hno, Set.not_nonempty_iff_eq_empty.mp h, ncard_empty]

private theorem lt_zero_iff_of_close {x y ε : ℝ} (hε : 0 ≤ ε)
    (hx : ε < |x|) (hxy : |x-y| ≤ ε) : (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hxy
  by_cases h : x < 0
  · rw [abs_of_neg h] at hx
    have hy : y < 0 := by linarith
    simp [h,hy,not_lt.mpr h.le,not_lt.mpr hy.le]
  · have hx0 : 0 ≤ x := le_of_not_gt h
    rw [abs_of_nonneg hx0] at hx
    have hx' : 0 < x := hε.trans_lt hx
    have hy' : 0 < y := by linarith
    simp [hx',hy',h,not_lt.mpr hy'.le]

theorem gaussianGridSignCount_eq_of_close {a b ε : ℝ} (hε : 0 ≤ ε) (m : ℕ)
    (ω η : ℕ → ℝ)
    (hm : ∀ j ≤ m+1, ε < |gaussianRegularProcess (gaussianGridPoint a b m j) ω|)
    (hc : ∀ j ≤ m+1, |gaussianRegularProcess (gaussianGridPoint a b m j) ω -
      gaussianRegularProcess (gaussianGridPoint a b m j) η| ≤ ε) :
    gaussianGridSignCount a b m ω = gaussianGridSignCount a b m η := by
  unfold gaussianGridSignCount
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  obtain ⟨hlneg,hlpos⟩ := lt_zero_iff_of_close hε (hm j hj'.le) (hc j hj'.le)
  obtain ⟨hrneg,hrpos⟩ := lt_zero_iff_of_close hε
    (hm (j+1) (Nat.succ_le_of_lt hj')) (hc (j+1) (Nat.succ_le_of_lt hj'))
  simp only [mul_neg_iff, hlneg, hlpos, hrneg, hrpos]

end KacLimitSet2611
