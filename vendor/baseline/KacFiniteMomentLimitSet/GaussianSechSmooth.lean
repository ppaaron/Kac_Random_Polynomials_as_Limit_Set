import KacFiniteMomentLimitSet.FilteredDerivativeVariance
import KacFiniteMomentLimitSet.GaussianWeightedOperations

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Set
open scoped ContDiff

namespace KacFiniteMomentLimitSet

theorem polynomialGaussianDerivativeL2_euler (P : ℝ[X]) {u : ℝ} (hu : 0 < u) :
    polynomialGaussianDerivativeL2 P u = ((Real.cosh u)⁻¹ ^ 2 / Real.tanh u) • polynomialGaussianSeriesL2 (P * X) u := by
  have hy : 0 < Real.tanh u := by simpa only [Real.tanh_zero] using real_tanh_strictMono hu
  rw [polynomialGaussianDerivativeL2, polynomialGaussianSeriesL2, ← gaussianWeightedSeriesL2_const_mul]
  congr 1
  funext n
  rw [polynomialTanhDerivativeWeight_division P hy.ne', eval_mul, eval_X]
  ring

theorem hasDerivAt_polynomialGaussianSeriesL2_euler (P : ℝ[X]) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (polynomialGaussianSeriesL2 P)
      (((Real.cosh u)⁻¹ ^ 2 / Real.tanh u) • polynomialGaussianSeriesL2 (P * X) u) u := by
  rw [← polynomialGaussianDerivativeL2_euler P hu]
  exact hasDerivAt_polynomialGaussianSeriesL2 P u

theorem contDiffOn_gaussianEulerCoefficient :
    ContDiffOn ℝ ∞ (fun u : ℝ => (Real.cosh u)⁻¹ ^ 2 / Real.tanh u) (Ioi 0) := by
  have hCosh : ContDiff ℝ ∞ (fun u : ℝ => (Real.cosh u)⁻¹ ^ 2) := by
    exact (Real.contDiff_cosh.inv (fun u => (Real.cosh_pos u).ne')).pow 2
  have hTanh : ContDiff ℝ ∞ Real.tanh := by
    rw [show Real.tanh = (fun u => Real.sinh u / Real.cosh u) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun u => (Real.cosh_pos u).ne')
  apply hCosh.contDiffOn.div hTanh.contDiffOn
  intro u hu
  exact (show 0 < Real.tanh u by simpa only [Real.tanh_zero] using real_tanh_strictMono hu).ne'

theorem polynomialGaussianSeriesL2_contDiffOn_nat (r : ℕ) :
    ∀ P : ℝ[X], ContDiffOn ℝ r (polynomialGaussianSeriesL2 P) (Ioi 0) := by
  induction r with
  | zero =>
    intro P
    apply contDiffOn_zero.mpr
    exact fun u _ => (hasDerivAt_polynomialGaussianSeriesL2 P u).continuousAt.continuousWithinAt
  | succ r ih =>
    intro P
    rw [show (↑(r + 1) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by simp]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    refine ⟨fun u _ => (hasDerivAt_polynomialGaussianSeriesL2 P u).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hLe : (r : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)
    have hProduct := (contDiffOn_gaussianEulerCoefficient.of_le hLe).smul (ih (P * X))
    apply hProduct.congr
    intro u hu
    exact (hasDerivAt_polynomialGaussianSeriesL2_euler P hu).deriv

theorem polynomialGaussianSeriesL2_contDiffOn (P : ℝ[X]) :
    ContDiffOn ℝ ∞ (polynomialGaussianSeriesL2 P) (Ioi 0) :=
  contDiffOn_infty.mpr (fun r => polynomialGaussianSeriesL2_contDiffOn_nat r P)

theorem gaussianSechL2_eq_raw_series (u : ℝ) :
    gaussianSechL2 u = (Real.cosh u)⁻¹ • polynomialGaussianSeriesL2 1 u := by
  unfold gaussianSechL2 sechHilbertSeries polynomialGaussianSeriesL2 gaussianWeightedSeriesL2
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro n
  rw [smul_smul]
  simp only [eval_one, one_mul, sechFeature]

theorem gaussianSechL2_contDiffOn : ContDiffOn ℝ ∞ gaussianSechL2 (Ioi 0) := by
  have hCosh : ContDiff ℝ ∞ (fun u : ℝ => (Real.cosh u)⁻¹) := by
    exact Real.contDiff_cosh.inv (fun u => (Real.cosh_pos u).ne')
  have h := hCosh.contDiffOn.smul (polynomialGaussianSeriesL2_contDiffOn 1)
  exact h.congr (fun u _ => gaussianSechL2_eq_raw_series u)

end KacFiniteMomentLimitSet
