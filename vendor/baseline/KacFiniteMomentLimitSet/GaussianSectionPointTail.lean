import KacFiniteMomentLimitSet.ComplexGaussianLinearTail
import KacFiniteMomentLimitSet.ComplexKernelMoments
import KacFiniteMomentLimitSet.ComplexSectionDerivative

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def gaussianSectionThreshold (u : ℝ) : ℝ := 4 * (Real.sqrt (8 * u) + u)

theorem gaussian_complex_section_point_tail {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {Z : Ω → ℕ → ℝ}
    (hZ : MeasurePreserving Z R gaussianCoefficientMeasure) {σ u : ℝ} (hσ : |σ| = 1) (hu : 0 < u)
    (n : ℕ) {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    R.real {ω | gaussianSectionThreshold u <
      ‖complexNormalizedSection (fun j => σ ^ j * Z ω (n - j)) n z‖} ≤ 4 * Real.exp (-u) := by
  let c (j : ℕ) := ((Complex.cosh z)⁻¹ * Complex.tanh z ^ j) * (σ : ℂ) ^ j
  have hNorm (j : ℕ) : ‖c j‖ = ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j‖ := by
    simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hσ, one_pow, mul_one]
  have hSquares : (∑ j : Fin (n + 1), ‖c j.val‖ ^ 2) ≤ (16 : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖c j‖ ^ 2) (n + 1)]
    simp_rw [hNorm]
    exact complex_kac_kernel_square_sum hx hy n
  have hIndex : Function.Injective (fun j : Fin (n + 1) => n - j.val) := by
    intro i j h
    apply Fin.ext
    change n - i.val = n - j.val at h
    have hi := i.isLt
    have hj := j.isLt
    omega
  have h := gaussian_complex_linear_tail hZ (fun j : Fin (n + 1) => n - j.val) hIndex
    (fun j => c j.val) (by norm_num : (0 : ℝ) ≤ 16) hu hSquares
  have hSum (ω : Ω) : (∑ j : Fin (n + 1), c j.val * (Z ω (n - j.val) : ℂ)) =
      complexNormalizedSection (fun j => σ ^ j * Z ω (n - j)) n z := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => c j * (Z ω (n - j) : ℂ)) (n + 1)]
    unfold complexNormalizedSection
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simpa only [hSum, gaussianSectionThreshold, show (16 : ℝ) / 2 = 8 by norm_num] using h

theorem gaussianSectionThreshold_le {u : ℝ} (hu : 1 ≤ u) : gaussianSectionThreshold u ≤ 16 * u := by
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hSq := Real.sq_sqrt (mul_nonneg (show (0 : ℝ) ≤ 8 by norm_num) hu₀)
  have hRoot : Real.sqrt (8 * u) ≤ 3 * u := by
    nlinarith [Real.sqrt_nonneg (8 * u), mul_nonneg hu₀ (sub_nonneg.mpr hu)]
  unfold gaussianSectionThreshold
  linarith only [hRoot]

end KacFiniteMomentLimitSet
