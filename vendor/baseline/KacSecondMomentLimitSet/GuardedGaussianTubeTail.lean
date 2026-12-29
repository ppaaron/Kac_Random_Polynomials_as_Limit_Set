import KacSecondMomentLimitSet.GuardedGaussianDiskTail
import KacSecondMomentLimitSet.RealTubeDiskCover

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 KacFiniteMomentLimitSet Set Finset

namespace KacSecondMomentLimitSet

theorem guarded_gaussian_tube_tail {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M)
    {a b R ρ : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hR : 0 ≤ R) (hρ : ρ ≤ 1/16)
    (hLeft : (1/2)*Real.log (m : ℝ)+R+1/4 ≤ a)
    (hRight : b ≤ (1/2)*Real.log (M : ℝ)-R-1/4) (h : ℝ) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ ((⌈(b-a)/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*
        (4*Real.exp (1/2 : ℝ))*Real.exp (-h/(32*Real.exp (-R))) ∧
      ∀ g ∉ E, ∀ z ∈ closedRealTube a b ρ,
        ‖maskedGaussianKacField {i | i < m ∨ M ≤ i} g z‖ ≤ h := by
  have hC (u : ℝ) (hu : u ∈ realTubeDiskGrid a b) := real_tube_disk_grid_mem hab hu
  obtain ⟨E,hE,hProb,hGood⟩ := guarded_gaussian_finite_disk_tail (realTubeDiskGrid a b) hm hmM hR
    (fun u hu => ha.trans (hC u hu).1)
    (fun u hu => hLeft.trans (hC u hu).1)
    (fun u hu => (hC u hu).2.trans hRight) h
  refine ⟨E,hE,hProb.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (real_tube_disk_grid_card a b)) (by positivity)) (by positivity)
  · intro g hg z hz
    obtain ⟨u,hu,hzu⟩ := real_tube_disk_grid_cover hρ hz
    exact hGood g hg u hu z hzu

end KacSecondMomentLimitSet
