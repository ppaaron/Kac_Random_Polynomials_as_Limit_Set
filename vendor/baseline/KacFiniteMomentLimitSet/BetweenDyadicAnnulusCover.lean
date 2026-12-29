import KacFiniteMomentLimitSet.ShallowTanhGeometry

set_option autoImplicit false

open Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exists_dyadic_log_annulus_between {lo hi : ℕ} {t : ℝ}
    (htLo : 1 / (2 : ℝ) ^ hi ≤ t) (htHi : t < 1 / (2 : ℝ) ^ lo) :
    ∃ u ∈ Finset.Icc lo hi, t ∈ Icc (1 / (2 : ℝ) ^ u) (2 / (2 : ℝ) ^ u) := by
  have htOne : t ≤ 1 := htHi.le.trans ((div_le_one (by positivity : (0 : ℝ) < 2 ^ lo)).mpr
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (Icc_subset_finite_dyadic_log_annuli hi ⟨htLo, htOne⟩)
  obtain ⟨huR, hut⟩ := Set.mem_iUnion.mp hu
  have huLo : lo ≤ u := by
    by_contra h
    have huLe : u ≤ lo := by omega
    have hPow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) huLe
    have hInv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ u) hPow
    linarith only [htHi, hut.1, hInv]
  exact ⟨u, Finset.mem_Icc.mpr ⟨huLo, by have h := Finset.mem_range.mp huR; omega⟩, hut⟩

theorem tanh_window_subset_dyadic_annuli_between {a b : ℝ} {lo hi : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hLower : 1 / (2 : ℝ) ^ hi ≤ Real.exp (-2 * b))
    (hUpper : 4 * Real.exp (-2 * a) < 1 / (2 : ℝ) ^ lo) :
    Icc (Real.tanh a) (Real.tanh b) ⊆
      ⋃ u ∈ Finset.Icc lo hi,
        (fun t : ℝ => Real.exp (-t)) '' Icc (1 / (2 : ℝ) ^ u) (2 / (2 : ℝ) ^ u) := by
  intro y hy
  have hyPos : 0 < y := (tanh_positive_of_positive (zero_lt_one.trans_le ha)).trans_le hy.1
  have hLogA := Real.log_le_log (tanh_positive_of_positive (zero_lt_one.trans_le ha)) hy.1
  have hLogB := Real.log_le_log hyPos hy.2
  have hA := (sparseLogCoordinate_scale_bounds ha).2.1
  have hB := (sparseLogCoordinate_scale_bounds hb).1
  have htLo : 1 / (2 : ℝ) ^ hi ≤ -Real.log y := by
    dsimp only [sparseLogCoordinate] at hB
    linarith only [hLower, hB, hLogB]
  have htHi : -Real.log y < 1 / (2 : ℝ) ^ lo := by
    dsimp only [sparseLogCoordinate] at hA
    linarith only [hUpper, hA, hLogA]
  obtain ⟨u, hu, hut⟩ := exists_dyadic_log_annulus_between htLo htHi
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, -Real.log y, hut, ?_⟩⟩
  change Real.exp (- -Real.log y) = y
  rw [neg_neg, Real.exp_log hyPos]

end KacFiniteMomentLimitSet
