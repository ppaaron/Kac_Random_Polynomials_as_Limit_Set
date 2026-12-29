import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem measure_intersection_disjoint_coefficient_blocks
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (D : ι → Finset ℕ) (hD : ∀ r s, r ≠ s → Disjoint (D r) (D s))
    (E : ∀ r, Set (D r → ℝ)) (hE : ∀ r, MeasurableSet (E r)) (S : Finset ι) :
    μ (⋂ r ∈ S, (fun ω (i : D r) => ξ i ω) ⁻¹' E r) =
      ∏ r ∈ S, μ ((fun ω (i : D r) => ξ i ω) ⁻¹' E r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let U := S.biUnion D
    let X (ω : Ω) (i : D a) := ξ i ω
    let Y (ω : Ω) (i : U) := ξ i ω
    have hDU : Disjoint (D a) U := by
      apply Finset.disjoint_left.mpr
      intro i hiA hiU
      obtain ⟨r, hr, hiR⟩ := Finset.mem_biUnion.mp hiU
      exact (Finset.disjoint_left.mp (hD a r (by intro h; subst r; exact ha hr))) hiA hiR
    let π (r : S) (x : U → ℝ) (i : D r) : ℝ :=
      x ⟨i, Finset.mem_biUnion.mpr ⟨r, r.property, i.property⟩⟩
    let A : Set (U → ℝ) := ⋂ r : S, π r ⁻¹' E r
    have hπ (r : S) : Measurable (π r) := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    have hA : MeasurableSet A := MeasurableSet.iInter (fun r : S => (hE r).preimage (hπ r))
    have hPrev : Y ⁻¹' A = ⋂ r ∈ S, (fun ω (i : D r) => ξ i ω) ⁻¹' E r := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter, A, π, Y]
      exact ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r r.property⟩
    have hAll : (⋂ r ∈ insert a S, (fun ω (i : D r) => ξ i ω) ⁻¹' E r) = X ⁻¹' E a ∩ Y ⁻¹' A := by
      rw [hPrev]
      ext ω
      simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨h a (Or.inl rfl), fun r hr => h r (Or.inr hr)⟩
      · rintro ⟨hA, hS⟩ r (hr | hr)
        · subst r
          exact hA
        · exact hS r hr
    have hXY : IndepFun X Y μ := iIndepFun.indepFun_finset (D a) U hDU hξ hm
    rw [hAll, hXY.measure_inter_preimage_eq_mul (E a) A (hE a) hA, hPrev, ih, Finset.prod_insert ha]

theorem measureReal_intersection_disjoint_coefficient_blocks
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (D : ι → Finset ℕ) (hD : ∀ r s, r ≠ s → Disjoint (D r) (D s))
    (E : ∀ r, Set (D r → ℝ)) (hE : ∀ r, MeasurableSet (E r)) (S : Finset ι) :
    μ.real (⋂ r ∈ S, (fun ω (i : D r) => ξ i ω) ⁻¹' E r) =
      ∏ r ∈ S, μ.real ((fun ω (i : D r) => ξ i ω) ⁻¹' E r) := by
  simp only [measureReal_def, measure_intersection_disjoint_coefficient_blocks ξ hξ hm D hD E hE S,
    ENNReal.toReal_prod]

end KacFiniteMomentLimitSet
