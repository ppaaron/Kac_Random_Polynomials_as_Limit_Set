import KacFiniteMomentLimitSet.FilteredCoefficientNorm
import KacFiniteMomentLimitSet.FilteredUniformBranch

set_option autoImplicit false

open Polynomial Finset Set Metric

namespace KacFiniteMomentLimitSet

noncomputable def complexEulerTransportCoefficient (j q : ℕ) (z : ℂ) : ℂ :=
  Complex.cosh z ^ (2 * j + 1) * aeval (Complex.tanh z) (eulerTransportPolynomial j q)

noncomputable def filteredComplexJetCoefficient (k : ℕ) (P : ℝ[X]) (q : ℕ) (z : ℂ) : ℂ :=
  (∑ j ∈ range (k + 1), (P.coeff j : ℂ) * complexEulerTransportCoefficient j q z) /
    Complex.sqrt (filteredComplexVariance P z)

theorem complexEulerTransportCoefficient_uniform_scale_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j q : ℕ, j ≤ k → q ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ 1 / 4 →
        ‖complexEulerTransportCoefficient j q z‖ ≤ B * Real.cosh u ^ (2 * j + 1) := by
  classical
  choose B hB hPoly using fun i : Fin (k + 1) × Fin (k + 1) =>
    real_polynomial_complex_unit_disk_bound (eulerTransportPolynomial i.1.val i.2.val)
  let C : ℝ := 1 + ∑ i : Fin (k + 1) × Fin (k + 1), (2 * Real.exp 1) ^ (2 * i.1.val + 1) * B i
  have hNonneg (i : Fin (k + 1) × Fin (k + 1)) :
      0 ≤ (2 * Real.exp 1) ^ (2 * i.1.val + 1) * B i := mul_nonneg (by positivity) (hB i).le
  have hC : 0 < C := by
    have hSum := sum_nonneg (fun i (_hi : i ∈ (univ : Finset (Fin (k + 1) × Fin (k + 1)))) => hNonneg i)
    dsimp only [C]
    linarith only [hSum]
  refine ⟨C, hC, ?_⟩
  intro j q hj hq u hu z hz
  let i : Fin (k + 1) × Fin (k + 1) := (⟨j, by omega⟩, ⟨q, by omega⟩)
  have hSingle : (2 * Real.exp 1) ^ (2 * j + 1) * B i ≤ C := by
    have h : (2 * Real.exp 1) ^ (2 * i.1.val + 1) * B i ≤
        ∑ t : Fin (k + 1) × Fin (k + 1), (2 * Real.exp 1) ^ (2 * t.1.val + 1) * B t :=
      single_le_sum (fun t _ => hNonneg t) (mem_univ i)
    dsimp only [C]
    exact h.trans (by linarith)
  have hTanh : ‖Complex.tanh z‖ ≤ 1 :=
    (complex_tanh_strip_lt_one (complex_disk_real_geometry hu hz).1 (complex_disk_real_geometry hu hz).2.1).le
  have hPolynomial := hPoly i (Complex.tanh z) hTanh
  have hPower := pow_le_pow_left₀ (norm_nonneg _) (complex_cosh_local_scale_bound hu hz) (2 * j + 1)
  rw [mul_pow] at hPower
  calc
    _ = ‖Complex.cosh z‖ ^ (2 * j + 1) *
        ‖aeval (Complex.tanh z) (eulerTransportPolynomial j q)‖ := by
      rw [complexEulerTransportCoefficient, norm_mul, norm_pow]
    _ ≤ ((2 * Real.exp 1) ^ (2 * j + 1) * Real.cosh u ^ (2 * j + 1)) * B i :=
      mul_le_mul hPower hPolynomial (norm_nonneg _) (by positivity)
    _ = ((2 * Real.exp 1) ^ (2 * j + 1) * B i) * Real.cosh u ^ (2 * j + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSingle (by positivity)

theorem filteredComplexJetCoefficient_uniform_bound (k : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ q : ℕ, q ≤ k → ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ →
        ‖filteredComplexJetCoefficient k P q z‖ ≤ C := by
  obtain ⟨ρ, hρ, hρ₁, hBranch⟩ := filteredComplexVariance_uniform_neighborhood k
  obtain ⟨B, hB, hScale⟩ := complexEulerTransportCoefficient_uniform_scale_bound k
  obtain ⟨A, hA, hCoeff⟩ := scaled_polynomial_coefficient_uniform_bound k
  refine ⟨ρ, 2 * ((k + 1 : ℕ) : ℝ) * A * B, hρ, hρ₁, by positivity, ?_⟩
  intro P hP hDegree u hu q hq z hz
  have hSmall : ‖z - (u : ℂ)‖ ≤ 1 / 4 := hz.trans (hρ₁.trans (by norm_num))
  have hV := filteredGaussianVariance_positive hP hu
  have hLower := (hBranch P hP hDegree u hu z hz).2.2
  have hDen : 0 < ‖Complex.sqrt (filteredComplexVariance P z)‖ := by
    have hSquare := complex_sqrt_norm_square (filteredComplexVariance P z)
    nlinarith only [hV, hLower, hSquare, norm_nonneg (Complex.sqrt (filteredComplexVariance P z))]
  have hRatio : Real.sqrt (filteredGaussianVariance P u) ≤ 2 * ‖Complex.sqrt (filteredComplexVariance P z)‖ := by
    have hSquare := complex_sqrt_norm_square (filteredComplexVariance P z)
    have hRootSquare := Real.sq_sqrt hV.le
    nlinarith only [hSquare, hRootSquare, hLower, Real.sqrt_nonneg (filteredGaussianVariance P u), hDen]
  have hTerm (j : ℕ) (hj : j ∈ range (k + 1)) :
      ‖(P.coeff j : ℂ) * complexEulerTransportCoefficient j q z‖ ≤
        A * B * Real.sqrt (filteredGaussianVariance P u) := by
    have hjk : j ≤ k := by simp only [Finset.mem_range] at hj; omega
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |P.coeff j| * (B * Real.cosh u ^ (2 * j + 1)) :=
        mul_le_mul_of_nonneg_left (hScale j q hjk hq u hu z hSmall) (abs_nonneg _)
      _ = B * (|P.coeff j| * Real.cosh u ^ (2 * j + 1)) := by ring
      _ ≤ B * (A * Real.sqrt (filteredGaussianVariance P u)) :=
        mul_le_mul_of_nonneg_left (hCoeff P hDegree u hu j hjk) hB.le
      _ = _ := by ring
  have hNumerator : ‖∑ j ∈ range (k + 1), (P.coeff j : ℂ) * complexEulerTransportCoefficient j q z‖ ≤
      ((k + 1 : ℕ) : ℝ) * (A * B * Real.sqrt (filteredGaussianVariance P u)) := by
    exact (norm_sum_le _ _).trans (by simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hTerm)
  rw [filteredComplexJetCoefficient, norm_div]
  apply (div_le_iff₀ hDen).mpr
  have hMul := mul_le_mul_of_nonneg_left hRatio (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * (A * B))
  exact hNumerator.trans (by nlinarith only [hMul])

end KacFiniteMomentLimitSet
