import KacSecondMomentLimitSet.SecondMomentOutsideFiniteDisks
import KacSecondMomentLimitSet.RealTubeDiskCover

set_option autoImplicit false

open MeasureTheory Finset KacLimitSet2611 KacFiniteMomentLimitSet Set

namespace KacSecondMomentLimitSet

theorem second_moment_outside_tube_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (J : Finset ℕ) {m M : ℕ} (hJ : ∀ j ∈ J, j < m ∨ M ≤ j) (hm : 0 < m) (hmM : m ≤ M)
    (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1) {a b R ρ h : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hR : 0 ≤ R) (hρ : ρ ≤ 1/16) (hh : 0 < h)
    (hLeft : (1/2)*Real.log (m : ℝ)+R+1/4 ≤ a)
    (hRight : b ≤ (1/2)*Real.log (M : ℝ)-R-1/4) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤
      160*((⌈(b-a)/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*Real.exp (-2*R)/h^2 ∧
      ∀ ξ ∉ E, ∀ t : Bool, ∀ z ∈ closedRealTube a b ρ, ‖finiteIidKacField J (β t) ξ z‖ ≤ h := by
  have hC (u : ℝ) (hu : u ∈ realTubeDiskGrid a b) := real_tube_disk_grid_mem hab hu
  obtain ⟨E,hE,hProb,hGood⟩ := second_moment_outside_finite_disks hM hMean hSecond J hJ hm hmM β hβ
    (realTubeDiskGrid a b) hR hh (fun u hu => ha.trans (hC u hu).1)
    (fun u hu => hLeft.trans (hC u hu).1) (fun u hu => (hC u hu).2.trans hRight)
  refine ⟨E,hE,hProb.trans ?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (real_tube_disk_grid_card a b)) (by norm_num : (0 : ℝ) ≤ 160))
      (Real.exp_pos _).le) (sq_nonneg h)
  · intro ξ hξ t z hz
    obtain ⟨u,hu,hzu⟩ := real_tube_disk_grid_cover hρ hz
    exact hGood ξ hξ t u hu z hzu

end KacSecondMomentLimitSet
