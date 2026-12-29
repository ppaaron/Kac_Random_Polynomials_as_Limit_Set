import KacSecondMomentLimitSet.FiniteIidKacDiskTail
import KacSecondMomentLimitSet.OutsideKernelFiniteMass

set_option autoImplicit false

open MeasureTheory Metric Complex Finset KacLimitSet2611 KacFiniteMomentLimitSet Set

namespace KacSecondMomentLimitSet

theorem second_moment_outside_disk_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (J : Finset ℕ) {m M : ℕ} (hJ : ∀ j ∈ J, j < m ∨ M ≤ j) (hm : 0 < m) (hmM : m ≤ M)
    {σ : ℝ} (hσ : |σ| = 1) {u R h : ℝ} (hu : 2 ≤ u) (hR : 0 ≤ R) (hh : 0 < h)
    (hLeft : (1/2)*Real.log (m : ℝ)+R+1/4 ≤ u)
    (hRight : u ≤ (1/2)*Real.log (M : ℝ)-R-1/4) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤ 80*Real.exp (-2*R)/h^2 ∧
      ∀ ξ ∉ E, ∀ z : ℂ, ‖z-(u : ℂ)‖ ≤ 1/8 → ‖finiteIidKacField J σ ξ z‖ ≤ h := by
  have hVariance (θ : ℝ) : (∑ j ∈ J, ‖(Complex.cosh (circleMap (u : ℂ) (1/4) θ))⁻¹*
      Complex.tanh (circleMap (u : ℂ) (1/4) θ)^j‖^2) ≤ 20*Real.exp (-2*R) := by
    let z : ℂ := circleMap (u : ℂ) (1/4) θ
    have hDist : ‖z-(u : ℂ)‖ ≤ 1/4 :=
      (mem_sphere_iff_norm.mp (circleMap_mem_sphere (u : ℂ) (by norm_num : (0 : ℝ) ≤ 1/4) θ)).le
    have hGeom := complex_disk_real_geometry hu hDist
    have hRe : |z.re-u| ≤ 1/4 := by
      simpa only [Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm (z-(u : ℂ))).trans hDist
    exact outside_kernel_finite_square_mass J hJ hGeom.1 hGeom.2.1 hm hmM hR
      (by linarith only [hLeft,(abs_le.mp hRe).1]) (by linarith only [hRight,(abs_le.mp hRe).2])
  obtain ⟨E,hE,hProb,hGood⟩ := finite_iid_kac_disk_tail hM hMean hSecond J hσ hu
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) ≤ 1/4) hh hVariance
  refine ⟨E,hE,hProb.trans_eq (by ring),?_⟩
  intro ξ hξ z hz
  exact hGood ξ hξ z (by norm_num at hz ⊢; exact hz)

end KacSecondMomentLimitSet
