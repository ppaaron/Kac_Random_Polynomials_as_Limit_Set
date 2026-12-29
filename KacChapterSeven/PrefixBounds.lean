import KacChapterSeven.RowDeviation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem prefixSD_pos {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (r : ℕ) :
    0 < prefixSD m b r := by
  have h := prefix_variance hm b r
  have h' : 0 ≤ ∑ i ∈ Finset.range r, V m b i :=
    Finset.sum_nonneg (fun _ _ => variance_nonneg _ _)
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun hz => by rw [←hz] at h; linarith)

theorem prefixSD_mono {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) :
    Monotone (prefixSD m b) := by
  intro i j hij
  apply le_of_sq_le_sq _ (prefixSD_pos hm _ _).le
  rw [prefix_variance hm,prefix_variance hm]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hij) (fun _ _ _ => variance_nonneg _ _)) _

theorem prefix_amplitude {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) {r i : ℕ} (hi : i < r) :
    |b i| ≤ prefixSD m b r * √(m i) := by
  have hpos : 0 < m i := by linarith only [hm i]
  have h : b i ^ 2 / m i ≤ prefixSD m b r ^ 2 := by
    rw [prefix_variance hm]
    exact (V_bounds hm b i).1.trans ((Finset.single_le_sum
      (f := V m b) (fun _ _ => variance_nonneg _ _) (Finset.mem_range.mpr hi)).trans
        (le_add_of_nonneg_left zero_le_one))
  apply le_of_sq_le_sq _ (mul_nonneg (prefixSD_pos hm _ _).le (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt hpos.le]
  exact (div_le_iff₀ hpos).mp h

theorem row_variance_bound {m b : Path} (hm : ∀ i, 2 ≤ m i) {r : ℕ → ℕ} {s : Finset ℕ}
    {R : ℕ} (hr : ∀ j ∈ s, r j ≤ R) :
    rowVariance m b r s ≤ (prefixSD m b R * √(s.card:ℝ))^2 := by
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  apply le_trans (Finset.sum_le_card_nsmul s _ (prefixSD m b R ^ 2) ?_)
  · rw [nsmul_eq_mul]
  · exact fun j hj => pow_le_pow_left₀ (prefixSD_pos hm _ _).le
      (prefixSD_mono hm _ (hr j hj)) _

end KacChapterSeven
