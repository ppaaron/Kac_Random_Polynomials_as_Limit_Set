import KacFiniteMomentLimitSet.ThresholdRowFamily

set_option autoImplicit false

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem sum_bad_thresholds_eq_active
    {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)) (p : Bool × ℕ → ℕ → Prop) :
    (∑ r ∈ (Finset.univ : Finset S).filter (fun r : S => ¬p r.val (w r).val), ((w r).val : ℝ)) =
      ∑ s ∈ (activeThresholdRows S w).filter (fun s => ¬p s (positiveThresholdHeight S w s)),
        (positiveThresholdHeight S w s : ℝ) := by
  classical
  rw [Finset.sum_filter, activeThresholdRows, Finset.filter_filter, Finset.sum_filter]
  rw [← Finset.sum_coe_sort S (fun s : Bool × ℕ =>
    if 0 < extendedThreshold S w s ∧ ¬p s (positiveThresholdHeight S w s)
    then (positiveThresholdHeight S w s : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro r _
  have hExt := extendedThreshold_on_subtype S w r
  by_cases hz : (w r).val = 0
  · have hNo : ¬0 < extendedThreshold S w r := by rw [hExt, hz]; omega
    rw [if_neg (not_and.mpr (fun h _ => hNo h))]
    by_cases hp : ¬p r (w r).val
    · rw [if_pos hp, hz, Nat.cast_zero]
    · rw [if_neg hp]
  · have hPos : 0 < (w r).val := by omega
    have hHeight : positiveThresholdHeight S w r = (w r).val := by
      dsimp only [positiveThresholdHeight]
      rw [hExt, max_eq_right (by omega)]
    rw [hExt, hHeight]
    simp only [hPos, true_and]

end KacFiniteMomentLimitSet
