import KacSecondMomentLimitSet.MaskedGaussianDiskTail

set_option autoImplicit false

open MeasureTheory Metric Complex KacLimitSet2611 KacFiniteMomentLimitSet Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem masked_gaussian_finite_disk_tail (A : Set ℕ) (C : Finset ℝ) {R σ : ℝ}
    (hC : ∀ u ∈ C, 2 ≤ u) (hR : 0 < R) (hR₁ : R ≤ 1/4) (hσ : 0 < σ)
    (hVariance : ∀ u ∈ C, ∀ θ : ℝ,
      (∑' j : ℕ, ‖maskedGaussianKacWeight A (circleMap (u : ℂ) R θ) j‖^2) ≤ σ^2) (h : ℝ) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ (C.card : ℝ)*(4*Real.exp (1/2 : ℝ))*Real.exp (-h/(4*σ)) ∧
      ∀ g ∉ E, ∀ u ∈ C, ∀ z : ℂ, ‖z-(u : ℂ)‖ ≤ R/2 → ‖maskedGaussianKacField A g z‖ ≤ h := by
  classical
  have hEach (u : C) := masked_gaussian_disk_tail A (hC u u.property) hR hR₁ hσ
    (hVariance u u.property) h
  choose E hE hProb hGood using hEach
  refine ⟨⋃ u : C, E u,MeasurableSet.iUnion hE,?_,?_⟩
  · exact (measureReal_iUnion_fintype_le E).trans ((sum_le_sum (fun u _ => hProb u)).trans_eq (by
      simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      ring))
  · intro g hg u hu z hz
    exact hGood ⟨u,hu⟩ g (fun h => hg (Set.mem_iUnion.mpr ⟨⟨u,hu⟩,h⟩)) z hz

end KacSecondMomentLimitSet
