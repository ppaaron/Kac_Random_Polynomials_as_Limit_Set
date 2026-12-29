import KacFiniteMomentLimitSet.FilteredHighCircleEnvelope
import KacFiniteMomentLimitSet.CircleEnvelopeMeasurable

set_option autoImplicit false

open MeasureTheory Complex Metric Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def finiteCoefficientExtension (D : Finset ℕ) (x : D → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if hi : i ∈ D then x ⟨i, hi⟩ else 0

theorem finiteCoefficientExtension_on_mem (D : Finset ℕ) (x : D → ℝ) {i : ℕ} (hi : i ∈ D) :
    finiteCoefficientExtension D x i = x ⟨i, hi⟩ := by
  classical
  simp only [finiteCoefficientExtension, dif_pos hi]

theorem finiteCoefficientExtension_measurable (D : Finset ℕ) (i : ℕ) :
    Measurable (fun x : D → ℝ => finiteCoefficientExtension D x i) := by
  classical
  by_cases hi : i ∈ D
  · simpa only [finiteCoefficientExtension, dif_pos hi] using measurable_pi_apply (⟨i, hi⟩ : D)
  · simp only [finiteCoefficientExtension, dif_neg hi]
    exact measurable_const

noncomputable def filteredFiniteBlockCircleEvent (α : ℕ → ℝ) (E F D A : Finset ℕ)
    (t : ℝ) (h q : ℕ) (r : ℝ) : Set (A → ℝ) :=
  {x | r ≤ filteredHighCircleEnvelope (fun i x => α i * finiteCoefficientExtension A x i) E F D t h q x}

theorem filteredFiniteBlockCircleEvent_measurable (α : ℕ → ℝ) (E F D A : Finset ℕ)
    (t : ℝ) (h q : ℕ) (r : ℝ) : MeasurableSet (filteredFiniteBlockCircleEvent α E F D A t h q r) := by
  have hMeas : Measurable (filteredHighCircleEnvelope (fun i x => α i * finiteCoefficientExtension A x i) E F D t h q) :=
    centeredCoefficientCircleEnvelope_measurable
      (fun i : D => fun x => α i * finiteCoefficientExtension A x i)
      (fun i => (finiteCoefficientExtension_measurable A i).const_mul (α i))
      (fun i : D => filteredHighDerivativeKernel E F t h q i)
      (fun i => filteredHighDerivativeKernel_measurable E F t h q i) _ _
  exact measurableSet_le measurable_const hMeas

theorem filteredFiniteBlockCircleEvent_preimage {Ω : Type*} (X : ℕ → Ω → ℝ)
    (α : ℕ → ℝ) (E F D A : Finset ℕ) (hDA : D ⊆ A) (t : ℝ) (h q : ℕ) (r : ℝ) :
    (fun ω (i : A) => X i ω) ⁻¹' filteredFiniteBlockCircleEvent α E F D A t h q r =
      {ω | r ≤ filteredHighCircleEnvelope (fun i ω => α i * X i ω) E F D t h q ω} := by
  ext ω
  have hEval (z : ℂ) :
      (∑ i : D, ((α i * finiteCoefficientExtension A (fun i : A => X i ω) i : ℝ) : ℂ) *
        filteredHighDerivativeKernel E F t h q i z) =
      ∑ i : D, ((α i * X i ω : ℝ) : ℂ) * filteredHighDerivativeKernel E F t h q i z := by
    apply Finset.sum_congr rfl
    intro i _
    rw [finiteCoefficientExtension_on_mem A _ (hDA i.property)]
  simp only [Set.mem_preimage, Set.mem_setOf_eq, filteredFiniteBlockCircleEvent,
    filteredHighCircleEnvelope, centeredCoefficientCircleEnvelope, hEval]

end KacFiniteMomentLimitSet
