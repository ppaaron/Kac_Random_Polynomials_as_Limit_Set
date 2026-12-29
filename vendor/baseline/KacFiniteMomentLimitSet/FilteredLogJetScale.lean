import KacFiniteMomentLimitSet.WeightedLogJetCoercivity

set_option autoImplicit false

open Finset Polynomial KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def filteredLogDerivativeScale (P : ℝ[X]) (F : Finset ℕ) (t : ℝ) (q : ℕ) : ℝ :=
  Real.sqrt (∑ j ∈ F, (P.eval (j : ℝ) * kacLogDerivativeWeight t q j) ^ 2)

theorem filteredLogDerivativeScale_pos_of_mem
    {P : ℝ[X]} {F : Finset ℕ} {t : ℝ} {q j : ℕ}
    (hj : j ∈ F) (hjPos : 0 < j) (hP : P.eval (j : ℝ) ≠ 0) :
    0 < filteredLogDerivativeScale P F t q := by
  apply Real.sqrt_pos.mpr
  have hWeight : 0 < kacLogDerivativeWeight t q j :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hjPos) _) (Real.exp_pos _)
  exact (sq_pos_of_ne_zero (mul_ne_zero hP hWeight.ne')).trans_le
    (Finset.single_le_sum (s := F)
      (f := fun i : ℕ => (P.eval (i : ℝ) * kacLogDerivativeWeight t q i) ^ 2)
      (fun i _ => sq_nonneg (P.eval (i : ℝ) * kacLogDerivativeWeight t q i)) hj)

theorem filteredLogDerivativeScale_le_scale
    (P : ℝ[X]) (F : Finset ℕ) (t : ℝ) (q : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ j ∈ F, |P.eval (j : ℝ)| ≤ A) :
    filteredLogDerivativeScale P F t q ≤ A * kacLogDerivativeScale F t q := by
  have hLeft : 0 ≤ ∑ j ∈ F, (P.eval (j : ℝ) * kacLogDerivativeWeight t q j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hRight : 0 ≤ ∑ j ∈ F, (kacLogDerivativeWeight t q j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSum : (∑ j ∈ F, (P.eval (j : ℝ) * kacLogDerivativeWeight t q j) ^ 2) ≤
      A ^ 2 * ∑ j ∈ F, (kacLogDerivativeWeight t q j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h := pow_le_pow_left₀ (abs_nonneg _) (hP j hj) 2
    rw [sq_abs] at h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hA (Real.sqrt_nonneg _))).mp
  dsimp only [filteredLogDerivativeScale, kacLogDerivativeScale]
  rw [mul_pow, Real.sq_sqrt hLeft, Real.sq_sqrt hRight]
  exact hSum

theorem pow_mul_filteredLogDerivativeScale_le_peak
    (P : ℝ[X]) (F : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ j ∈ F, |P.eval (j : ℝ)| ≤ A) :
    t ^ q * filteredLogDerivativeScale P F t q ≤ A * Real.sqrt (F.card : ℝ) * kacLogDerivativePeak q := by
  calc
    _ ≤ t ^ q * (A * kacLogDerivativeScale F t q) :=
      mul_le_mul_of_nonneg_left (filteredLogDerivativeScale_le_scale P F t q hA hP) (pow_nonneg ht _)
    _ = A * (t ^ q * kacLogDerivativeScale F t q) := by ring
    _ ≤ A * (Real.sqrt (F.card : ℝ) * kacLogDerivativePeak q) :=
      mul_le_mul_of_nonneg_left (pow_mul_kacLogDerivativeScale_le F ht q) hA
    _ = _ := by ring

end KacFiniteMomentLimitSet
