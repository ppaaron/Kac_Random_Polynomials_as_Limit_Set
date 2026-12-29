import KacSecondMomentLimitSet.CylindricalEventApproximation
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacSecondMomentLimitSet
open scoped symmDiff

/-- A uniform fraction of each finite-coordinate event can be made
to visit E at arbitrarily late degrees. The trial need not use an
independent set of coefficients. -/
def CylinderTrials (P : Measure (ℕ → ℝ)) (E : ℕ → Set (ℕ → ℝ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Finset ℕ) (B : Set (S → ℝ)), MeasurableSet B →
    ∀ N : ℕ, ∃ D : Set (ℕ → ℝ),
      (∀ x ∈ D, ∃ n ≥ N, x ∈ E n) ∧
      δ * P.real (cylinder S B) ≤ P.real (cylinder S B ∩ D)

theorem cylinder_recurrence {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {E : ℕ → Set (ℕ → ℝ)} (hm : ∀ n, MeasurableSet (E n)) (ht : CylinderTrials P E) :
    ∀ᵐ x ∂P, ∃ᶠ n in atTop, x ∈ E n := by
  obtain ⟨δ,hδ,h⟩ := ht
  simp only [frequently_atTop,ae_all_iff]
  intro N
  let A := {x | ¬ ∃ n ≥ N, x ∈ E n}
  have ha : MeasurableSet A := by
    change MeasurableSet {x | ∃ n ≥ N, x ∈ E n}ᶜ
    simp only [setOf_exists,setOf_and]
    exact (MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (hm n)).compl
  rw [ae_iff]
  change P A = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hne
  have hp := lt_of_le_of_ne (measureReal_nonneg (μ := P) (s := A)) (Ne.symm hne)
  obtain ⟨S,B,hb,he⟩ := exists_cylindrical_event_approximation (μ := P) ha
    (show 0 < min (P.real A / 2) (δ * (P.real A / 2)) by positivity)
  obtain ⟨D,hd,hp'⟩ := h S B hb N
  have hsub : cylinder S B ∩ D ⊆ cylinder S B ∆ A := by
    rintro x ⟨hx,hdx⟩
    exact Or.inl ⟨hx,not_not.mpr (hd x hdx)⟩
  have hdiff := abs_measureReal_sub_le_measureReal_symmDiff (μ := P)
    (hb.cylinder S).nullMeasurableSet ha.nullMeasurableSet
  have hlt : P.real A / 2 < P.real (cylinder S B) := by
    linarith only [(abs_le.mp hdiff).1, (lt_min_iff.mp he).1]
  exact (not_lt.mpr (hp'.trans (measureReal_mono hsub)))
    ((lt_min_iff.mp he).2.trans (mul_lt_mul_of_pos_left hlt hδ))

end KacChapterSeven
