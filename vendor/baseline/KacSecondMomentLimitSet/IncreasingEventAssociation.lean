import KacSecondMomentLimitSet.FiniteProductAssociation

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem associated_increasing_events {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {P : Measure Ω} (hP : UnitAssociated P) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAUp : ∀ x ∈ A, ∀ y, x ≤ y → y ∈ A) (hBUp : ∀ x ∈ B, ∀ y, x ≤ y → y ∈ B) :
    P.real A * P.real B ≤ P.real (A ∩ B) := by
  classical
  have hRange (E : Set Ω) (x : Ω) : 0 ≤ E.indicator (fun _ => (1 : ℝ)) x ∧ E.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [hx]
  have hMono (E : Set Ω) (hUp : ∀ x ∈ E, ∀ y, x ≤ y → y ∈ E) : Monotone (E.indicator (fun _ => (1 : ℝ))) := by
    intro x y hxy
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hUp x hx y hxy), le_refl]
    · rw [Set.indicator_of_notMem hx]
      exact (hRange E y).1
  have hh := hP (A.indicator (fun _ => (1 : ℝ))) (B.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hA) (measurable_const.indicator hB) (hRange A) (hRange B)
    (hMono A hAUp) (hMono B hBUp)
  have hIdentity : (fun x => A.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) x) =
      (A ∩ B).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  rw [hIdentity, integral_indicator_const 1 hA, integral_indicator_const 1 hB,
    integral_indicator_const 1 (hA.inter hB)] at hh
  simpa only [smul_eq_mul, mul_one] using hh

theorem associated_increasing_finite_intersection {Ω ι : Type*} [Preorder Ω] [MeasurableSpace Ω]
    [Countable ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : UnitAssociated P) (E : ι → Set Ω) (hMeas : ∀ i, MeasurableSet (E i))
    (hUp : ∀ i x, x ∈ E i → ∀ y, x ≤ y → y ∈ E i) (S : Finset ι) :
    (∏ i ∈ S, P.real (E i)) ≤ P.real (⋂ i ∈ S, E i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let A := ⋂ j ∈ S, E j
    have hA : MeasurableSet A := MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => hMeas j))
    have hAUp : ∀ x ∈ A, ∀ y, x ≤ y → y ∈ A := by
      intro x hx y hxy
      exact mem_iInter.mpr (fun j => mem_iInter.mpr (fun hj =>
        hUp j x (mem_iInter.mp (mem_iInter.mp hx j) hj) y hxy))
    have hCorr := associated_increasing_events hP (hMeas i) hA (hUp i) hAUp
    have hEq : (⋂ j ∈ insert i S, E j) = E i ∩ A := by ext x; simp [A]
    rw [Finset.prod_insert hi, hEq]
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans hCorr

end KacSecondMomentLimitSet
