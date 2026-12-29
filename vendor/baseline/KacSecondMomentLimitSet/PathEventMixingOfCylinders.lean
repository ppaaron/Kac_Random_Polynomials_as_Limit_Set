import KacSecondMomentLimitSet.CylindricalEventApproximation
import KacSecondMomentLimitSet.JointEventApproximation

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology symmDiff

namespace KacSecondMomentLimitSet

theorem path_event_mixing_of_cylinders
    {Ω ι κ : Type*} [MeasurableSpace Ω] {α : ι → Type*} {β : κ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)]
    {P : Measure Ω} {μ : Measure (∀ i, α i)} {ν : Measure (∀ j, β j)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ∀ i, α i) (Y : ℕ → Ω → ∀ j, β j)
    (hX : ∀ n, MeasurePreserving (X n) P μ) (hY : ∀ n, MeasurePreserving (Y n) P ν)
    (hCyl : ∀ (S : Finset ι) (T : Finset κ) (A : Set (∀ i : S, α i)) (B : Set (∀ j : T, β j)),
      MeasurableSet A → MeasurableSet B →
        Tendsto (fun n => P.real ((X n ⁻¹' cylinder S A) ∩ (Y n ⁻¹' cylinder T B))) atTop
          (𝓝 (μ.real (cylinder S A)*ν.real (cylinder T B))))
    {A : Set (∀ i, α i)} {B : Set (∀ j, β j)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => P.real ((X n ⁻¹' A) ∩ (Y n ⁻¹' B))) atTop (𝓝 (μ.real A*ν.real B)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,C,hC,hAC⟩ := exists_cylindrical_event_approximation (μ := μ) hA (show 0 < ε/16 by positivity)
  obtain ⟨T,D,hD,hBD⟩ := exists_cylindrical_event_approximation (μ := ν) hB (show 0 < ε/16 by positivity)
  have hCylC : MeasurableSet (cylinder S C) := hC.cylinder
  have hCylD : MeasurableSet (cylinder T D) := hD.cylinder
  have hAC' : μ.real (A ∆ cylinder S C) < ε/16 := by simpa only [symmDiff_comm] using hAC
  have hBD' : ν.real (B ∆ cylinder T D) < ε/16 := by simpa only [symmDiff_comm] using hBD
  have hJoint (n : ℕ) : |P.real ((X n ⁻¹' A) ∩ (Y n ⁻¹' B))-
      P.real ((X n ⁻¹' cylinder S C) ∩ (Y n ⁻¹' cylinder T D))| < ε/8 := by
    have h := intersection_probability_symmDiff_error (P := P) (hA.preimage (hX n).measurable)
      (hB.preimage (hY n).measurable) (hCylC.preimage (hX n).measurable) (hCylD.preimage (hY n).measurable)
    rw [← Set.preimage_symmDiff,← Set.preimage_symmDiff,
      (hX n).measureReal_preimage (hA.symmDiff hCylC).nullMeasurableSet,
      (hY n).measureReal_preimage (hB.symmDiff hCylD).nullMeasurableSet] at h
    linarith
  have hProduct : |μ.real A*ν.real B-μ.real (cylinder S C)*ν.real (cylinder T D)| < ε/8 := by
    have h := product_probability_symmDiff_error (μ := μ) (ν := ν) hA hB hCylC hCylD
    linarith
  have hNear := (Metric.tendsto_nhds.mp (hCyl S T C D hC hD)) (ε/2) (by positivity)
  filter_upwards [hNear] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hFirst := hJoint n
  have hTri₁ := abs_sub_le (P.real ((X n ⁻¹' A) ∩ (Y n ⁻¹' B)))
    (P.real ((X n ⁻¹' cylinder S C) ∩ (Y n ⁻¹' cylinder T D))) (μ.real A*ν.real B)
  have hTri₂ := abs_sub_le (P.real ((X n ⁻¹' cylinder S C) ∩ (Y n ⁻¹' cylinder T D)))
    (μ.real (cylinder S C)*ν.real (cylinder T D)) (μ.real A*ν.real B)
  rw [abs_sub_comm (μ.real A*ν.real B)] at hProduct
  linarith only [hFirst,hProduct,hn,hTri₁,hTri₂,hε]

end KacSecondMomentLimitSet
