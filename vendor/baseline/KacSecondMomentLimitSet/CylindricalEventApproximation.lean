import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra

set_option autoImplicit false

open MeasureTheory Set
open scoped symmDiff

namespace KacSecondMomentLimitSet

theorem measurable_cylinders_is_set_algebra {ι : Type*} (α : ι → Type*) [∀ i, MeasurableSpace (α i)] :
    IsSetAlgebra (measurableCylinders α) where
  empty_mem := empty_mem_measurableCylinders α
  compl_mem := fun _ => compl_mem_measurableCylinders
  union_mem := fun _ _ => union_mem_measurableCylinders

theorem exists_cylindrical_event_approximation
    {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : Measure (∀ i, α i)} [IsFiniteMeasure μ] {A : Set (∀ i, α i)}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ι) (B : Set (∀ i : S, α i)), MeasurableSet B ∧ μ.real (cylinder S B ∆ A) < ε := by
  classical
  have hCover : ∃ D : Set (Set (∀ i, α i)), D.Countable ∧ D ⊆ measurableCylinders α ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ},Set.countable_singleton _,?_,?_⟩
    · intro B hB
      rw [Set.mem_singleton_iff] at hB
      subst B
      exact univ_mem_measurableCylinders α
    · simp
  obtain ⟨C,hC,hDiff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (measurable_cylinders_is_set_algebra α).isSetRing hCover generateFrom_measurableCylinders.symm
    hA (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨S,B,hB,rfl⟩ := (mem_measurableCylinders C).mp hC
  refine ⟨S,B,hB,?_⟩
  have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hDiff
  simpa only [ENNReal.toReal_ofReal hε.le] using h

end KacSecondMomentLimitSet
