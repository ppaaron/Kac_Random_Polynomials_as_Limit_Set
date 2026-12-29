import KacFiniteMomentLimitSet.SignedLocalAbel
import KacFiniteMomentLimitSet.SharedComplexApproximation

set_option autoImplicit false

open MeasureTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem signed_complex_tail_of_two_interval_tails {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] (f g : Ω → ℕ → ℝ)
    {N d : ℕ} {A s B u a V W : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u)
    (hF : R.real {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r <
      |∑ i ∈ Finset.Ico l r, f ω i|} ≤ V)
    (hG : R.real {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r <
      |∑ i ∈ Finset.Ico l r, g ω i|} ≤ W) :
    R.real {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n, n + 1 ≤ N ∧ ∃ z : ℂ,
      0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧ 2 * complexCouplingErrorBound A s B u d a <
        ‖(Complex.cosh z)⁻¹ * ∑ j ∈ Finset.range (n + 1),
          (((σ ^ j * interleaveKacCoefficients (f ω) (g ω) (n - j) : ℝ)) : ℂ) * Complex.tanh z ^ j‖} ≤ V + W := by
  let EF := {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r < |∑ i ∈ Finset.Ico l r, f ω i|}
  let EG := {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧ coefficientIntervalThreshold A s B u d l r < |∑ i ∈ Finset.Ico l r, g ω i|}
  have hS : 0 ≤ localCouplingSlope A s u d := by unfold localCouplingSlope; positivity
  have hE : 0 ≤ localCouplingIntercept A s B u d := by
    unfold localCouplingIntercept localCouplingSlope partialBlockThreshold
    positivity
  apply le_trans (measureReal_mono (μ := R) (s₂ := EF ∪ EG) ?_)
    ((measureReal_union_le _ _).trans (add_le_add hF hG))
  intro ω hBad
  by_contra hNot
  have hf : ∀ l ≤ N, ∀ r ≤ N, l ≤ r → |∑ i ∈ Finset.Ico l r, f ω i| ≤
      localCouplingSlope A s u d * Real.sqrt ((r - l : ℕ) : ℝ) + localCouplingIntercept A s B u d := by
    intro l hl r hr hlr
    exact (le_of_not_gt (fun h => hNot (Or.inl ⟨l, hl, r, hr, hlr, h⟩))).trans
      (coefficientIntervalThreshold_affine_sqrt hA hu)
  have hg : ∀ l ≤ N, ∀ r ≤ N, l ≤ r → |∑ i ∈ Finset.Ico l r, g ω i| ≤
      localCouplingSlope A s u d * Real.sqrt ((r - l : ℕ) : ℝ) + localCouplingIntercept A s B u d := by
    intro l hl r hr hlr
    exact (le_of_not_gt (fun h => hNot (Or.inr ⟨l, hl, r, hr, hlr, h⟩))).trans
      (coefficientIntervalThreshold_affine_sqrt hA hu)
  obtain ⟨σ, hσ, n, hn, z, hx, ha, hy, hError⟩ := hBad
  have h := signed_reversed_interleave_complex_bound hS hE hσ hn hf hg hx hy
  have hExp : Real.exp (-z.re) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith only [ha])
  have hScale := mul_le_mul_of_nonneg_right hExp hE
  have hBound : 72 * localCouplingSlope A s u d + 36 * Real.exp (-z.re) * localCouplingIntercept A s B u d ≤
      2 * complexCouplingErrorBound A s B u d a := by
    unfold complexCouplingErrorBound
    nlinarith only [hScale]
  exact (not_lt_of_ge (h.trans hBound)) hError

end KacFiniteMomentLimitSet
