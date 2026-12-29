import KacSecondMomentLimitSet.GuardedGaussianSquareMass
import KacSecondMomentLimitSet.MaskedGaussianFiniteDiskTail

set_option autoImplicit false

open MeasureTheory Metric Complex KacLimitSet2611 KacFiniteMomentLimitSet Set Finset

namespace KacSecondMomentLimitSet

theorem guarded_gaussian_finite_disk_tail (C : Finset ℝ) {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M)
    {R : ℝ} (hR : 0 ≤ R) (hC : ∀ u ∈ C, 2 ≤ u)
    (hLeft : ∀ u ∈ C, (1/2)*Real.log (m : ℝ)+R+1/4 ≤ u)
    (hRight : ∀ u ∈ C, u ≤ (1/2)*Real.log (M : ℝ)-R-1/4) (h : ℝ) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ (C.card : ℝ)*(4*Real.exp (1/2 : ℝ))*Real.exp (-h/(32*Real.exp (-R))) ∧
      ∀ g ∉ E, ∀ u ∈ C, ∀ z : ℂ, ‖z-(u : ℂ)‖ ≤ 1/8 →
        ‖maskedGaussianKacField {i | i < m ∨ M ≤ i} g z‖ ≤ h := by
  have hVariance (u : ℝ) (hu : u ∈ C) (θ : ℝ) :
      (∑' j : ℕ, ‖maskedGaussianKacWeight {i | i < m ∨ M ≤ i} (circleMap (u : ℂ) (1/4) θ) j‖^2) ≤
        (8*Real.exp (-R))^2 := by
    let z : ℂ := circleMap (u : ℂ) (1/4) θ
    have hDist : ‖z-(u : ℂ)‖ ≤ 1/4 :=
      (mem_sphere_iff_norm.mp (circleMap_mem_sphere (u : ℂ) (by norm_num : (0 : ℝ) ≤ 1/4) θ)).le
    have hGeometry := complex_disk_real_geometry (hC u hu) hDist
    have hRe : |z.re-u| ≤ 1/4 := by
      simpa only [Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm (z-(u : ℂ))).trans hDist
    apply guarded_gaussian_outside_variance_scale hGeometry.1 hGeometry.2.1 hm hmM hR
    · linarith only [(abs_le.mp hRe).1,hLeft u hu]
    · linarith only [(abs_le.mp hRe).2,hRight u hu]
  have hTail := masked_gaussian_finite_disk_tail {i | i < m ∨ M ≤ i} C hC
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) ≤ 1/4)
    (by positivity : 0 < 8*Real.exp (-R)) hVariance h
  convert hTail using 1 <;> norm_num <;> ring

end KacSecondMomentLimitSet
