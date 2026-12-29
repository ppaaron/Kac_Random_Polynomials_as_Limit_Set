import KacSecondMomentLimitSet.MaskedGaussianAnalytic
import KacSecondMomentLimitSet.FiniteLagBandField

set_option autoImplicit false

open MeasureTheory Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem masked_gaussian_full_field (g : ℕ → ℝ) (z : ℂ) :
    maskedGaussianKacField Set.univ g z = gaussianComplexSechSeries g z := by
  classical
  rw [masked_gaussian_kac_field_series]
  have hCoeff : maskedGaussianCoefficient Set.univ g = g := by
    funext j
    simp only [maskedGaussianCoefficient,Set.mem_univ,if_true]
  rw [hCoeff]
  simp only [gaussianComplexSechSeries,filteredGaussianRaw,filteredComplexPowerSeries,Polynomial.eval_one,one_mul]
  rw [div_eq_mul_inv,mul_comm]

theorem masked_gaussian_finite_band (g : ℕ → ℝ) (m N : ℕ) (z : ℂ) :
    maskedGaussianKacField {i | m ≤ i ∧ i < m+N+1} g z = lagBandComplexField g m N z := by
  classical
  let S := Finset.Ico m (m+N+1)
  have hFinite : maskedGaussianKacField {i | m ≤ i ∧ i < m+N+1} g z =
      ∑ j ∈ S, (Complex.cosh z)⁻¹*Complex.tanh z^j*(g j : ℂ) := by
    unfold maskedGaussianKacField complexGaussianWeightedSeries
    rw [tsum_eq_sum (s := S) (fun j hj => by
      have hj' : j ∉ {i | m ≤ i ∧ i < m+N+1} := by simpa only [S,Finset.mem_Ico,Set.mem_setOf_eq] using hj
      simp only [maskedGaussianKacWeight,if_neg hj',zero_mul])]
    apply sum_congr rfl
    intro j hj
    have hj' : j ∈ {i | m ≤ i ∧ i < m+N+1} := Finset.mem_Ico.mp hj
    simp only [maskedGaussianKacWeight,if_pos hj']
  rw [hFinite,lag_band_complex_field_sum,Finset.mul_sum]
  have hIco : (∑ j ∈ S, (Complex.cosh z)⁻¹*Complex.tanh z^j*(g j : ℂ)) =
      ∑ j ∈ range (N+1), (Complex.cosh z)⁻¹*Complex.tanh z^(m+j)*(g (m+j) : ℂ) := by
    dsimp only [S]
    rw [show m+N+1 = m+(N+1) by omega,sum_Ico_eq_sub _ (Nat.le_add_right _ _),sum_range_add]
    ring
  rw [hIco]
  apply sum_congr rfl
  intro j hj
  ring

theorem gaussian_lag_band_decomposition_ae :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ m N : ℕ, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1/4 →
      gaussianComplexSechSeries g z = lagBandComplexField g m N z+
        maskedGaussianKacField {i | i < m ∨ m+N+1 ≤ i} g z := by
  classical
  filter_upwards [masked_gaussian_kac_terms_summable_ae] with g hg
  intro m N z hx hy
  let A : Set ℕ := {i | m ≤ i ∧ i < m+N+1}
  let B : Set ℕ := {i | i < m ∨ m+N+1 ≤ i}
  have hSplit : (fun j => maskedGaussianKacWeight Set.univ z j*(g j : ℂ)) =
      fun j => maskedGaussianKacWeight A z j*(g j : ℂ)+maskedGaussianKacWeight B z j*(g j : ℂ) := by
    funext j
    by_cases hj : j ∈ A
    · have hjB : j ∉ B := by dsimp only [A,Set.mem_setOf_eq] at hj; dsimp only [B,Set.mem_setOf_eq]; omega
      simp only [maskedGaussianKacWeight,Set.mem_univ,if_true,if_pos hj,if_neg hjB,zero_mul,add_zero]
    · have hjB : j ∈ B := by dsimp only [A,Set.mem_setOf_eq] at hj; dsimp only [B,Set.mem_setOf_eq]; omega
      simp only [maskedGaussianKacWeight,Set.mem_univ,if_true,if_neg hj,if_pos hjB,zero_mul,zero_add]
  rw [←masked_gaussian_full_field,←masked_gaussian_finite_band]
  change (∑' j, maskedGaussianKacWeight Set.univ z j*(g j : ℂ)) =
    (∑' j, maskedGaussianKacWeight A z j*(g j : ℂ))+(∑' j, maskedGaussianKacWeight B z j*(g j : ℂ))
  rw [hSplit]
  exact (hg A z hx hy).tsum_add (hg B z hx hy)

end KacSecondMomentLimitSet
