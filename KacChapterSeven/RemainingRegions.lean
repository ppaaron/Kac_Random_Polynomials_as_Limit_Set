import KacChapterSeven.UniformCoupling
import KacChapterSeven.UniformRootTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet
open KacFiniteMomentLimitSet (rowSign rowSign_abs)

/-- The part of the guard on [0,tanh(3 log T)] and its reflected image. -/
def UniformShallow : Prop :=
  ∀ V : ℝ, 0 < V → ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
    ∀ᶠ m in atTop, ∀ h L, SparseParameters h L → ∀ s : ℕ, Vstage h s ≤ V →
      (iidCoefficientMeasure (unitLaw h L s)).real (lateVisit (shallowBad δ) m) ≤ η

/-- Only the middle interval. Here u and q are chosen before the cutoff N.
The central comparison must work at every law with the given coupling bounds. -/
def UniformCentral : Prop :=
  ∀ V : ℝ, 0 < V → ∀ δ : ℝ, 0 < δ → ∃ u q : ℝ, 0 < u ∧ 0 < q ∧
    ∀ N : ℕ, ∀ η : ℝ, 0 < η →
    ∀ᶠ m in atTop, ∀ h L, SparseParameters h L → ∀ s : ℕ, Vstage h s ≤ V →
      ∀ Q, CoupledToGaussian (unitLaw h L s) Q →
        (∀ n ≥ N, Q.real (signedPrefixFailure rowSign u n) ≤ q) →
        (iidCoefficientMeasure (unitLaw h L s)).real (lateVisit (centralBad δ) m) ≤ η

theorem next_layer_from_regions (hsh : UniformShallow) (hct : UniformCentral) :
    UniformNextLayer := by
  intro r ε hε
  let V := (r:ℝ)+2
  have hv : 0 < V := by unfold V; positivity
  let δ := ε/8
  have hd : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨u,q,hu,hq,hcentral⟩ := hct V hv δ hd
  refine ⟨q*u^2/64, by positivity, ?_⟩
  intro h L hp s v _ hlo hsmall η hη
  obtain ⟨N,hN⟩ := uniform_stage_gaussian_coupling hp s rowSign_abs hu hq hsmall
  have he : 0 < η/3 := by positivity
  obtain ⟨m,hsub,h₁,h₂,h₃⟩ := ((unsafe_subset hd).and
    ((uniform_edge_tail hv (by norm_num : (0:ℝ) < 3) hd he).and
    ((hsh V hv δ hd _ he).and (hcentral N _ he)))).exists
  refine ⟨2^m,fun M hm hmatch => ?_⟩
  obtain ⟨Q,hQ,hbound⟩ := hN M hm hmatch
  have hvariance : Vstage h (s+1) ≤ V := by
    unfold v at hlo
    rw [stage_square hp] at hlo
    rw [Vstage,Finset.sum_range_succ,← add_assoc]
    exact hlo
  rw [show ε = 8*δ by unfold δ; ring]
  exact uniform_guard hm (s+1) hsub (h₁ h M hm _ hvariance) (h₂ h M hm _ hvariance)
    (h₃ h M hm _ hvariance Q hQ hbound)

theorem example_three_of_regions (hsh : UniformShallow) (hct : UniformCentral) :
    ExampleThree := example_three_of_C2 (next_layer_from_regions hsh hct)

end KacChapterSeven
