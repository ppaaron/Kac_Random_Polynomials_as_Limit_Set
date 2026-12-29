import KacSecondMomentLimitSet.GaussianJetDecay
import KacSecondMomentLimitSet.SymmetricRowQuadratic
import KacFiniteMomentLimitSet.SamplingKernelBudget
import KacLimitSet2611.GaussianSeparatedSmallBall

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators RealInnerProductSpace

namespace KacSecondMomentLimitSet

noncomputable def separatedJetCovariance {m : ℕ} (u : Fin m → ℝ) :
    Matrix (Fin m × Bool) (Fin m × Bool) ℝ :=
  Matrix.gram ℝ (fun p => gaussianJetL2 (if p.2 = true then Sum.inr (u p.1) else Sum.inl (u p.1)))

theorem separatedJetCovariance_entry_bound {m : ℕ} (u : Fin m → ℝ) {L : ℝ}
    (hSep : ∀ i j, L * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|)
    (p q : Fin m × Bool) :
    |separatedJetCovariance u p q - (if p = q then 1 else 0)| ≤
      if p.1 = q.1 then 0 else 4 * Real.exp (-L * |(p.1.val : ℝ) - (q.1.val : ℝ)|) := by
  classical
  rcases p with ⟨i, s⟩
  rcases q with ⟨j, t⟩
  change |⟪gaussianJetL2 (if s = true then Sum.inr (u i) else Sum.inl (u i)),
      gaussianJetL2 (if t = true then Sum.inr (u j) else Sum.inl (u j))⟫ -
      (if (i, s) = (j, t) then 1 else 0)| ≤ if i = j then 0 else _
  by_cases hij : i = j
  · subst j
    simp only [gaussianJetL2_same_time_orthonormal, Prod.mk.injEq, true_and, if_true, sub_self, abs_zero, le_refl]
  · have hPair : (i, s) ≠ (j, t) := fun h => hij (congrArg Prod.fst h)
    simp only [if_neg hij, if_neg hPair, sub_zero]
    have hh := gaussianJetL2_inner_abs_bound
      (if s = true then Sum.inr (u i) else Sum.inl (u i))
      (if t = true then Sum.inr (u j) else Sum.inl (u j))
    have hTimes (b : Bool) (x : ℝ) : (if b = true then Sum.inr x else Sum.inl x).elim id id = x := by
      split_ifs <;> rfl
    simp only [hTimes] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hSep i j])) (by norm_num))

theorem separatedJetCovariance_row_bound {m : ℕ} (u : Fin m → ℝ) {L : ℝ} (hL : 0 < L)
    (hSep : ∀ i j, L * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|)
    (p : Fin m × Bool) :
    (∑ q : Fin m × Bool, |separatedJetCovariance u p q - (if p = q then 1 else 0)|) ≤ 16 / L := by
  classical
  have hOff := geometric_off_diagonal_row_sum p.1 (Real.exp_pos (-L)).le
    (Real.exp_lt_one_iff.mpr (by linarith only [hL]))
  simp_rw [← exponential_sampling_kernel_geometric] at hOff
  have hTail := exponential_geometric_tail_bound hL
  have hOff' : (∑ j ∈ (univ.erase p.1), Real.exp (-L * |(p.1.val : ℝ) - (j.val : ℝ)|)) ≤ 2 / L := by
    refine hOff.trans ?_
    have hh := mul_le_mul_of_nonneg_left hTail (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [div_eq_mul_inv, mul_assoc] using hh
  calc
    _ ≤ ∑ q : Fin m × Bool, if p.1 = q.1 then 0 else
        4 * Real.exp (-L * |(p.1.val : ℝ) - (q.1.val : ℝ)|) :=
      sum_le_sum (fun q _ => separatedJetCovariance_entry_bound u hSep p q)
    _ = 8 * ∑ j ∈ (univ.erase p.1), Real.exp (-L * |(p.1.val : ℝ) - (j.val : ℝ)|) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have hTerm (j : Fin m) :
          (if p.1 = j then 0 else 4 * Real.exp (-L * |(p.1.val : ℝ) - (j.val : ℝ)|)) +
          (if p.1 = j then 0 else 4 * Real.exp (-L * |(p.1.val : ℝ) - (j.val : ℝ)|)) =
          if p.1 = j then 0 else 8 * Real.exp (-L * |(p.1.val : ℝ) - (j.val : ℝ)|) := by
        split_ifs <;> ring
      simp_rw [hTerm]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p.1)]
      simp only [if_true, add_zero]
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
    _ ≤ 8 * (2 / L) := mul_le_mul_of_nonneg_left hOff' (by norm_num)
    _ = _ := by ring

theorem separatedJetCovariance_uniform_nondegeneracy {m : ℕ} (u : Fin m → ℝ)
    (hSep : ∀ i j, 32 * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|) :
    (separatedJetCovariance u).PosDef ∧ (1 / 2 : ℝ) ^ (2 * m) ≤ (separatedJetCovariance u).det := by
  have hHermitian := Matrix.isHermitian_gram ℝ
    (fun p : Fin m × Bool => gaussianJetL2 (if p.2 = true then Sum.inr (u p.1) else Sum.inl (u p.1)))
  have hRow (p : Fin m × Bool) :
      (∑ q, |separatedJetCovariance u p q - (if p = q then 1 else 0)|) ≤ 1 / 2 := by
    simpa only [show (16 : ℝ) / 32 = 1 / 2 by norm_num] using
      separatedJetCovariance_row_bound u (by norm_num : (0 : ℝ) < 32) hSep p
  have hLower := real_hermitian_near_identity_quadratic_lower hHermitian (1 / 2) hRow
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hLower
  refine ⟨real_matrix_posDef_of_quadratic_lower hHermitian (by norm_num : (0 : ℝ) < 1 / 2) hLower, ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using
    real_hermitian_determinant_lower_of_quadratic hHermitian (by norm_num : (0 : ℝ) ≤ 1 / 2) hLower

end KacSecondMomentLimitSet
