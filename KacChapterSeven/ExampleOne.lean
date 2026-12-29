import KacChapterSeven.LayerLoss
import KacChapterSeven.OutwardLiminf

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem model_approximation : ModelApproximation := by
  intro δ hd
  apply frequently_atTop.mpr
  intro N
  have ht := tendsto_add_atTop_nat 1
  obtain ⟨k,hb,hp,hK,hl,hs⟩ := (layer_background.and ((ht.eventually prior_half).and
    ((ht.eventually (layerIndex_growth.eventually (eventually_ge_atTop (max 1 N)))).and
      ((ht.eventually (layer_loss_small hd)).and (ht.eventually layer_shared))))).exists
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show max 1 N ≤ layerIndex (k+1) from hK)
  have h : 0 < priorMass (k+1) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp
  exact ⟨layerIndex (k+1),h₂,layerClock (k+1),layerLoss (k+1),priorLaw (k+1),prior_prob h,
    layer_clock_weight h₁,hl,hb,hs⟩

theorem upper_window_estimate : UpperWindowEstimate :=
  upper_of_model model_approximation

theorem outward_whole_upper :
    ∀ᵐ x ∂iidCoefficientMeasure outwardLaw, ∃ᶠ n in atTop,
      1/π+KacSecondMomentLimitSet.d+1/10^8 < normalizedRootCount x univ n :=
  upper_recurrence upper_window_estimate

/-- Theorem 1.4(i). The two almost-sure endpoint inequalities hold for the
explicit density specified in Section 7.1. -/
theorem example_one_verified : ExampleOne :=
  example_one_of_upper upper_window_estimate

end KacChapterSeven
