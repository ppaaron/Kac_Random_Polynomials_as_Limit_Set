import KacLimitSet2611.FinProductDifference

/-! Uniform control of determinant differences for a fixed matrix size. -/

open Matrix
open scoped BigOperators

namespace KacLimitSet2611

theorem abs_prod_sub_prod_le_of_entry_bounds {k : ℕ} (a b : Fin k → ℝ) {C ε : ℝ}
    (hC : 1 ≤ C) (ha : ∀ i, |a i| ≤ C) (hb : ∀ i, |b i| ≤ C)
    (he : ∀ i, |a i-b i| ≤ ε) :
    |(∏ i, a i)-(∏ i, b i)| ≤ (k:ℝ)*ε*C^k := by
  let P (i j : Fin k) := if j = i then (1:ℝ) else if j < i then a j else b j
  rw [prod_fin_sub_prod_eq_sum]
  change |∑ i : Fin k, (a i-b i)*∏ j, P i j| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hprod (i : Fin k) : |∏ j, P i j| ≤ C^k := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin k, C := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro j _
        dsimp only [P]
        split
        · simpa only [abs_one] using hC
        · split
          · exact ha j
          · exact hb j
      _ = _ := by simp
  calc
    _ ≤ ∑ _ : Fin k, ε*C^k :=
      Finset.sum_le_sum (fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (he i) (hprod i) (abs_nonneg _) ((abs_nonneg _).trans (he i)))
    _ = _ := by simp [mul_assoc]

theorem abs_det_sub_det_le_of_entry_bounds {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    {C ε : ℝ} (hC : 1 ≤ C) (ha : ∀ i j, |A i j| ≤ C)
    (hb : ∀ i j, |B i j| ≤ C) (he : ∀ i j, |A i j-B i j| ≤ ε) :
    |A.det-B.det| ≤ (k.factorial:ℝ)*(k:ℝ)*ε*C^k := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), (k:ℝ)*ε*C^k := by
      apply Finset.sum_le_sum
      intro σ _
      have hσ : |((σ.sign : ℤ):ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ.sign with h | h <;> norm_num [h]
      rw [abs_mul, hσ, one_mul]
      exact abs_prod_sub_prod_le_of_entry_bounds _ _ hC
        (fun i => ha _ i) (fun i => hb _ i) (fun i => he _ i)
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

end KacLimitSet2611
