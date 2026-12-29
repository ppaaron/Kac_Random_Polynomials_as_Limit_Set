import KacLimitSet2611.WienerHopfFredholmBridge

/-! For a correction of fixed rank, entry bounds of order 1/n give
a determinant bound independent of matrix size. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

theorem abs_det_le_factorial_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {C : ℝ} (hA : ∀ i j, |A i j| ≤ C) :
    |A.det| ≤ ((Fintype.card ι).factorial:ℝ)*C^(Fintype.card ι) := by
  simp only [det_apply,Units.smul_def,zsmul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, C^(Fintype.card ι) := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |((σ.sign:ℤ):ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ.sign with hs | hs <;> norm_num [hs]
      rw [abs_mul,hs,one_mul,Finset.abs_prod]
      simpa only [Finset.prod_const,Finset.card_univ] using
        Finset.prod_le_prod (f := fun i => |A (σ i) i|) (g := fun _ => C)
          (s := Finset.univ) (fun _ _ => abs_nonneg _) (fun i _ => hA _ _)
    _ = _ := by simp [Fintype.card_perm]

theorem abs_det_one_add_le_of_rank_entries {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : ℕ) (hRank : A.rank ≤ r) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    |(1+A).det| ≤ ((r:ℝ)+1)*(1+(N:ℝ)*C)^r := by
  let a (k : ℕ) := (∑ p : Fin k → Fin N, (A.submatrix p p).det)/(k.factorial:ℝ)
  let u := (N:ℝ)*C
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hC
  have hB (k : ℕ) : |a k| ≤ if k≤r then u^k else 0 := by
    by_cases hk : k≤r
    · rw [if_pos hk]
      have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      dsimp only [a]
      rw [abs_div,abs_of_pos hf]
      apply (div_le_iff₀ hf).mpr
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : Fin k → Fin N, (k.factorial:ℝ)*C^k :=
          Finset.sum_le_sum (fun p _ => by
            simpa only [Fintype.card_fin] using
              abs_det_le_factorial_of_entries (A.submatrix p p) (fun i j => hA (p i) (p j)))
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
            nsmul_eq_mul,Nat.cast_pow,u,mul_pow]
          ring
    · rw [if_neg hk]
      have hz (p : Fin k → Fin N) : (A.submatrix p p).det = 0 := by
        by_contra hn
        have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
        have hr := Matrix.rank_of_isUnit (A.submatrix p p) hu
        have hle := (Matrix.rank_submatrix_le A p p).trans hRank
        rw [Fintype.card_fin] at hr
        omega
      simp only [a,hz,Finset.sum_const_zero,zero_div,abs_zero,le_refl]
  have he : (1+A).det = ∑ k ∈ Finset.range (N+1), a k := by
    simpa only [one_smul,one_pow,one_mul,a] using det_one_add_smul_ordered_expansion N A 1
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (N+1), if k≤r then u^k else 0 :=
      Finset.sum_le_sum (fun k _ => hB k)
    _ ≤ ∑ k ∈ Finset.range (r+1), u^k := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg hu _)
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
    _ ≤ ∑ _ ∈ Finset.range (r+1), (1+u)^r := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact (pow_le_pow_left₀ hu (by linarith : u≤1+u) k).trans
        (pow_le_pow_right₀ (by linarith : 1≤1+u) hk')
    _ = _ := by simp [u]

end KacLimitSet2611
