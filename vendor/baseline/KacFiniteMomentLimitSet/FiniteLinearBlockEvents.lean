import KacFiniteMomentLimitSet.FiniteBlockCircleEvents
import KacFiniteMomentLimitSet.LinearCoefficientJetSmallBox

set_option autoImplicit false

open MeasureTheory Set Finset

namespace KacFiniteMomentLimitSet

noncomputable def finiteLinearBlockEvent {d : ℕ} (b : Fin d → ℕ → ℝ)
    (D A : Finset ℕ) (j : Fin d) (r : ℝ) : Set (A → ℝ) :=
  {x | r ≤ |linearCoefficientJet b D (finiteCoefficientExtension A x) j|}

theorem finiteLinearBlockEvent_measurable {d : ℕ} (b : Fin d → ℕ → ℝ)
    (D A : Finset ℕ) (j : Fin d) (r : ℝ) : MeasurableSet (finiteLinearBlockEvent b D A j r) := by
  apply measurableSet_le measurable_const
  apply Measurable.abs
  exact Finset.measurable_sum D (fun i _ => (finiteCoefficientExtension_measurable A i).const_mul (b j i))

theorem finiteLinearBlockEvent_preimage {Ω : Type*} (X : ℕ → Ω → ℝ)
    {d : ℕ} (b : Fin d → ℕ → ℝ) (D A : Finset ℕ) (hDA : D ⊆ A) (j : Fin d) (r : ℝ) :
    (fun ω (i : A) => X i ω) ⁻¹' finiteLinearBlockEvent b D A j r =
      {ω | r ≤ |linearCoefficientJet b D (fun i => X i ω) j|} := by
  ext ω
  have hEval : linearCoefficientJet b D (finiteCoefficientExtension A (fun i : A => X i ω)) j =
      linearCoefficientJet b D (fun i => X i ω) j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [finiteCoefficientExtension_on_mem A _ (hDA hi)]
  simp only [Set.mem_preimage, finiteLinearBlockEvent, Set.mem_setOf_eq, hEval]

end KacFiniteMomentLimitSet
