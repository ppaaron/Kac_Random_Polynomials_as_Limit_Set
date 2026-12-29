import KacChapterSeven.LeadingTrial

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem abel_nonzero {x : Path} {n : ℕ} {b u : ℝ}
    (hu : 1 < u) (hb : 0 < b)
    (hx : ∀ i ≤ n, |∑ j ∈ Finset.range i, x j| ≤ b)
    (hn : 2*b < |x n|) : kacEval x n u ≠ 0 := by
  have hp := zero_lt_one.trans hu
  have hsum : |∑ j ∈ Finset.range n, u^j * ∑ i ∈ Finset.range (j+1), x i| ≤
      (∑ j ∈ Finset.range n, u^j) * b := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul,abs_of_pos (pow_pos hp j)]
    exact mul_le_mul_of_nonneg_left (hx _ (Finset.mem_range.mp hj)) (by positivity)
  have hbig : b < |∑ j ∈ Finset.range (n+1), x j| := by
    rw [Finset.sum_range_succ]
    have hh := abs_sub_abs_le_abs_sub (x n) (-(∑ j ∈ Finset.range n, x j))
    rw [abs_neg,sub_neg_eq_add,add_comm (x n)] at hh
    linarith only [hx n le_rfl,hh,hn]
  intro he
  rw [kacEval_abel_eq] at he
  have he' := congrArg abs (eq_neg_of_add_eq_zero_left he)
  rw [abs_neg,abs_mul,abs_of_pos (pow_pos hp _),abs_mul,abs_of_neg (by linarith : 1-u < 0),
    neg_sub] at he'
  have hle := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hu.le)
  rw [← mul_assoc,mul_geom_sum,← he'] at hle
  linarith only [hb,hle,mul_lt_mul_of_pos_left hbig (pow_pos hp n)]

theorem no_exterior {x : Path} {n : ℕ} {b : ℝ} (hb : 0 < b)
    (hx : ∀ σ : ℝ, |σ| = 1 → ∀ i ≤ n, |∑ j ∈ Finset.range i, σ^j * x j| ≤ b)
    (hn : 2*b < x n) : realRootCount (kacPolynomial x n) {y | 1 < |y|} = 0 := by
  rw [realRootCount,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro y hy hy'
  have he := Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  rw [kacPolynomial_eval] at he
  obtain ⟨σ,hs,heq⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * |y| = y := by
    rcases le_total 0 y with h|h
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h]; ring⟩
  apply abel_nonzero (x := fun j => σ^j * x j) (n := n) (u := |y|) hy' hb (hx σ hs)
  · rw [abs_mul,abs_pow,hs,one_pow,one_mul]
    exact hn.trans_le (le_abs_self _)
  · refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [mul_comm (σ^j),mul_assoc,← mul_pow,heq]

theorem trial_no_exterior {k n : ℕ} {x : Path} (hpre : ∑ i ∈ Finset.range n, |x i| ≤ markSize k)
    (hx : suffix n x ∈ trialSet k) :
    ∃ m ≥ n, realRootCount (kacPolynomial x m) {y | 1 < |y|} = 0 := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  have ht : 0 < markSize k := div_pos (height_pos k) (by norm_num)
  refine ⟨n+j.val,Nat.le_add_right _ _,no_exterior (b := 3*markSize k) (by positivity) ?_ ?_⟩
  · intro σ hs i hi
    have hsmall (l : ℕ) (hl : l ≤ n) :
        |∑ a ∈ Finset.range l, σ^a * x a| ≤ markSize k := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simp_rw [abs_mul,abs_pow,hs,one_pow,one_mul]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl)
        fun _ _ _ => abs_nonneg _).trans hpre
    by_cases h : i ≤ n
    · linarith only [hsmall i h,ht]
    · let r := i-n
      have hr : r ≤ j.val := by unfold r; omega
      have he : (∑ a ∈ Finset.range i, σ^a * x a) =
          (∑ a ∈ Finset.range n, σ^a * x a) +
            σ^n * ∑ a ∈ Finset.range r, σ^a * suffix n x a := by
        rw [show i = n+r by unfold r; omega, Finset.sum_range_add, Finset.mul_sum]
        simp only [suffix,pow_add,mul_assoc]
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_pow,hs,one_pow,one_mul]
      linarith only [hsmall n le_rfl,hj.1 σ hs r hr]
  · linarith only [show 16*markSize k < x (n+j.val) from hj.2,ht]

end KacChapterSeven
