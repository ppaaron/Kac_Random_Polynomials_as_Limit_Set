import KacChapterSeven.NegativeHalf

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem lower_window_estimate : LowerWindowEstimate :=
  outward_lower_of_negative negative_half_estimate

theorem outward_whole_lower :
    ∀ᵐ x ∂iidCoefficientMeasure outwardLaw, ∀ ε > (0:ℝ),
      ∃ᶠ n in atTop, normalizedRootCount x univ n < 1/(2*π) + ε := by
  have hall := ae_all_iff.mpr (fun k : ℕ => lower_recurrence lower_window_estimate (budget_pos k))
  filter_upwards [hall] with x hx ε hε
  obtain ⟨k,hk⟩ := (budget_summable.tendsto_atTop_zero.eventually (eventually_lt_nhds hε)).exists
  exact (hx k).mono (fun n hn => by linarith only [hk,hn])

theorem outward_liminf :
    ∀ᵐ x ∂iidCoefficientMeasure outwardLaw,
      liminf (normalizedRootCount x univ) atTop ≤ 1/(2*π) := by
  filter_upwards [outward_whole_lower] with x hx
  apply le_of_forall_pos_le_add
  intro ε he
  exact liminf_le_of_frequently_le ((hx ε he).mono (fun _ hn => hn.le))
    ⟨0,eventually_map.mpr (Eventually.of_forall (normalizedRootCount_nonneg x univ))⟩

theorem example_one_of_upper (h : UpperWindowEstimate) : ExampleOne :=
  example_one_of_windows lower_window_estimate h

end KacChapterSeven
