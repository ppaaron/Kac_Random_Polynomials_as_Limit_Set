import KacFiniteMomentLimitSet.MaskedPhaseLinearJet

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def filledCenteredCoefficient (J : Finset ℕ) (a m X : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i ∈ J then a i else X i + m i

noncomputable def deterministicRevealedMeanCoefficient (J : Finset ℕ) (a m : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i ∈ J then a i else m i

theorem linear_jet_filled_centered_decomposition {d : ℕ} (b : Fin d → ℕ → ℝ)
    (α : ℕ → ℝ) (J D : Finset ℕ) (a m X : ℕ → ℝ) (j : Fin d) :
    linearCoefficientJet b D (fun i => α i * filledCenteredCoefficient J a m X i) j =
      linearCoefficientJet (maskedPhaseLinearWeight b α J) D X j +
        linearCoefficientJet b D (fun i => α i * deterministicRevealedMeanCoefficient J a m i) j := by
  classical
  change (∑ i ∈ D, _) = (∑ i ∈ D, _) + ∑ i ∈ D, _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp only [filledCenteredCoefficient, deterministicRevealedMeanCoefficient, maskedPhaseLinearWeight, if_pos hi, zero_mul, zero_add]
  · simp only [filledCenteredCoefficient, deterministicRevealedMeanCoefficient, maskedPhaseLinearWeight, if_neg hi]
    ring

theorem sum_smul_filled_centered_decomposition
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D J : Finset ℕ) (hJD : J ⊆ D) (α a m X : ℕ → ℝ) (v : ℕ → V) :
    (∑ i ∈ D, (α i * filledCenteredCoefficient J a m X i) • v i) =
      (∑ i ∈ D \ J, (α i * X i) • v i) +
        (∑ i ∈ D \ J, (α i * m i) • v i) + ∑ i ∈ J, (α i * a i) • v i := by
  classical
  calc
    _ = (∑ i ∈ D \ J, (α i * filledCenteredCoefficient J a m X i) • v i) +
        ∑ i ∈ J, (α i * filledCenteredCoefficient J a m X i) • v i := (Finset.sum_sdiff hJD).symm
    _ = _ := by
      congr 1
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [filledCenteredCoefficient, if_neg (Finset.mem_sdiff.mp hi).2, mul_add, add_smul]
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [filledCenteredCoefficient, if_pos hi]

theorem masked_phase_square_sum_le (D J : Finset ℕ) (α m : ℕ → ℝ) (hα : ∀ i, |α i| = 1) :
    (∑ i ∈ D, (if i ∈ J then (0 : ℝ) else α i * m i) ^ 2) ≤ ∑ i ∈ D, m i ^ 2 := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ J
  · simp only [if_pos hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · have hSquare : α i ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
    simp only [if_neg hi, mul_pow, hSquare, one_mul, le_refl]

end KacFiniteMomentLimitSet
