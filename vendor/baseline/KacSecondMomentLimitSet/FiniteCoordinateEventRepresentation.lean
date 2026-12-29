import KacSecondMomentLimitSet.FiniteCoordinateEvents
import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

noncomputable def finiteSetExtension (J : Finset ℕ) (v : J → ℝ) (j : ℕ) : ℝ := by
  classical
  exact if hj : j ∈ J then v ⟨j,hj⟩ else 0

theorem measurable_finiteSetExtension (J : Finset ℕ) : Measurable (finiteSetExtension J) := by
  classical
  apply measurable_pi_lambda
  intro j
  by_cases hj : j ∈ J
  · simpa only [finiteSetExtension,dif_pos hj] using measurable_pi_apply (⟨j,hj⟩ : J)
  · simpa only [finiteSetExtension,dif_neg hj] using (measurable_const : Measurable (fun _ : J → ℝ => (0 : ℝ)))

theorem finite_set_extension_on_coordinates (J : Finset ℕ) (ξ : ℕ → ℝ) {j : ℕ} (hj : j ∈ J) :
    finiteSetExtension J (finiteSetVector J ξ) j = ξ j := by
  classical
  simp only [finiteSetExtension,dif_pos hj,finiteSetVector]

theorem finite_coordinate_event_representation (J : Finset ℕ) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (hInvariant : ∀ ξ g : ℕ → ℝ, (∀ j ∈ J, ξ j = g j) → (ξ ∈ E ↔ g ∈ E)) :
    ∃ A : Set (J → ℝ), MeasurableSet A ∧ finiteSetVector J ⁻¹' A = E := by
  let A := finiteSetExtension J ⁻¹' E
  refine ⟨A,(measurable_finiteSetExtension J) hE,?_⟩
  ext ξ
  exact (hInvariant ξ (finiteSetExtension J (finiteSetVector J ξ))
    (fun j hj => (finite_set_extension_on_coordinates J ξ hj).symm)).symm

end KacSecondMomentLimitSet
