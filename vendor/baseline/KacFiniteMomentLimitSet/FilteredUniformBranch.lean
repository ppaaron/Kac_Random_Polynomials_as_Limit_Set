import KacFiniteMomentLimitSet.FilteredComplexVarianceBound

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem complex_sqrt_square (z : ℂ) : Complex.sqrt z ^ 2 = z :=
  Complex.cpow_ofNat_inv_pow z 2

theorem complex_sqrt_norm_square (z : ℂ) : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, complex_sqrt_square]

theorem filteredComplexVariance_uniform_neighborhood (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ →
      ‖filteredComplexVariance P z - (filteredGaussianVariance P u : ℂ)‖ ≤ filteredGaussianVariance P u / 4 ∧
      filteredGaussianVariance P u / 2 ≤ (filteredComplexVariance P z).re ∧
      filteredGaussianVariance P u / 2 ≤ ‖filteredComplexVariance P z‖ := by
  obtain ⟨L, hL, hVariation⟩ := filteredComplexVariance_uniform_variation k
  let ρ : ℝ := min (1 / 8) (1 / (4 * L))
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos (by norm_num) (mul_pos (by norm_num) hL))
  refine ⟨ρ, hρ, min_le_left _ _, ?_⟩
  intro P hP hDegree u hu z hz
  have hSmall : ‖z - (u : ℂ)‖ < 1 / 4 := by
    have h := hz.trans (min_le_left (1 / 8) (1 / (4 * L)))
    linarith only [h]
  have hBound : ‖z - (u : ℂ)‖ ≤ 1 / (4 * L) := hz.trans (min_le_right _ _)
  have hProduct := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hL)).mp hBound
  have hCoeff : L * ‖z - (u : ℂ)‖ ≤ 1 / 4 := by nlinarith only [hProduct]
  have hV := filteredGaussianVariance_positive hP hu
  have h := hVariation P hP hDegree u hu z hSmall
  have hMul := mul_le_mul_of_nonneg_right hCoeff hV.le
  have hPerturb : ‖filteredComplexVariance P z - (filteredGaussianVariance P u : ℂ)‖ ≤ filteredGaussianVariance P u / 4 := by
    nlinarith only [h, hMul]
  have hRe := (Complex.abs_re_le_norm (filteredComplexVariance P z - (filteredGaussianVariance P u : ℂ))).trans hPerturb
  simp only [Complex.sub_re, Complex.ofReal_re] at hRe
  have hLowerRe : filteredGaussianVariance P u / 2 ≤ (filteredComplexVariance P z).re := by
    linarith only [(abs_le.mp hRe).1, hV]
  refine ⟨hPerturb, hLowerRe, ?_⟩
  exact hLowerRe.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem filteredGaussianComplexProcess_uniform_analytic (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧
      ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
        ∀ u : ℝ, 2 ≤ u → ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ →
          AnalyticAt ℂ (filteredGaussianComplexProcess P ω) z := by
  obtain ⟨ρ, hρ, hρ₁, hBranch⟩ := filteredComplexVariance_uniform_neighborhood k
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  filter_upwards [filteredGaussianRaw_analytic_ae] with ω hω
  intro P hP hDegree u hu z hz
  have hSmall : ‖z - (u : ℂ)‖ ≤ 1 / 4 := hz.trans (hρ₁.trans (by norm_num))
  obtain ⟨hRe, hIm, _⟩ := complex_disk_real_geometry hu hSmall
  have hLowerRe := (hBranch P hP hDegree u hu z hz).2.1
  have hRePos : 0 < (filteredComplexVariance P z).re :=
    (div_pos (filteredGaussianVariance_positive hP hu) (by norm_num)).trans_le hLowerRe
  have hSlit : filteredComplexVariance P z ∈ Complex.slitPlane := Or.inl hRePos
  have hVar := filteredComplexVariance_analytic P hRe hIm
  have hSqrt := ((Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) _ hSlit).comp
    (f := filteredComplexVariance P) (x := z) hVar
  have hVarNe : filteredComplexVariance P z ≠ 0 := by
    intro hZero
    rw [hZero, Complex.zero_re] at hRePos
    exact lt_irrefl _ hRePos
  have hSqrtNe : Complex.sqrt (filteredComplexVariance P z) ≠ 0 := by
    intro hZero
    have h := complex_sqrt_square (filteredComplexVariance P z)
    rw [hZero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
    exact hVarNe h.symm
  exact (hω P z hRe hIm).div hSqrt hSqrtNe

end KacFiniteMomentLimitSet
