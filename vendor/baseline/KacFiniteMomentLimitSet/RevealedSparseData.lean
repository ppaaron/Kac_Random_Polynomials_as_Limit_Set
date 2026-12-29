import KacFiniteMomentLimitSet.SparseOutliers
import KacFiniteMomentLimitSet.ConditionalTruncation
import KacFiniteMomentLimitSet.IndependentArrayFilling

set_option autoImplicit false

/-! The retained exponents and values are functions of the revealed
large-coefficient data, simultaneously for every row in a block. -/

open MeasureTheory ProbabilityTheory Set Finset

namespace KacFiniteMomentLimitSet

noncomputable def revealedCoefficient (B x : ℝ) : ℝ := by
  classical
  exact if |x| ≤ B then 0 else x

theorem revealedCoefficient_measurable (B : ℝ) : Measurable (revealedCoefficient B) := by
  classical
  exact Measurable.ite (truncationSet_measurable B) measurable_const measurable_id

theorem revealedCoefficient_zero_on_small {B x : ℝ} (hx : x ∈ truncationSet B) :
    revealedCoefficient B x = 0 := by
  change |x| ≤ B at hx
  simp [revealedCoefficient, hx]

theorem revealedCoefficient_eq_of_large {B x : ℝ} (hx : B < |x|) :
    revealedCoefficient B x = x := by simp [revealedCoefficient, not_le.mpr hx]

theorem revealedCoefficient_exceeds_iff {B τ x : ℝ} (hB : 0 ≤ B) (hBτ : B ≤ τ) :
    τ < |revealedCoefficient B x| ↔ τ < |x| := by
  by_cases hx : |x| ≤ B
  · rw [revealedCoefficient, if_pos hx, abs_zero]
    exact iff_of_false (not_lt.mpr (hB.trans hBτ)) (not_lt.mpr (hx.trans hBτ))
  · rw [revealedCoefficient, if_neg hx]

theorem sparseCutoff_minimum {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p) (j : ℕ) :
    (m : ℝ) ^ (2 / (p + 2)) ≤ sparseCutoff m p j := by
  unfold sparseCutoff
  apply Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg j))
  positivity

theorem retainedSupport_revealed {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    (n : ℕ) (ξ : ℕ → ℝ) :
    retainedSupport m p n (fun i => revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (ξ i)) =
      retainedSupport m p n ξ := by
  classical
  ext j
  simp only [retainedSupport, Finset.mem_filter]
  rw [revealedCoefficient_exceeds_iff (by positivity) (sparseCutoff_minimum hm hp j)]

theorem retained_value_is_revealed {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    {n j : ℕ} {ξ : ℕ → ℝ} (hj : j ∈ retainedSupport m p n ξ) :
    revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (ξ (n - j)) = ξ (n - j) := by
  have hLarge := (sparseCutoff_minimum hm hp j).trans_lt (Finset.mem_filter.mp hj).2
  exact revealedCoefficient_eq_of_large hLarge

theorem retained_support_event_measurable (m n : ℕ) (p : ℝ) :
    MeasurableSet {ξ : ℕ → ℝ | (retainedSupport m p n ξ).Nonempty} := by
  classical
  have hEq : {ξ : ℕ → ℝ | (retainedSupport m p n ξ).Nonempty} =
      ⋃ j : Fin (n + 1), {ξ : ℕ → ℝ | sparseCutoff m p j < |ξ (n - j)|} := by
    ext ξ
    simp only [retainedSupport, Finset.filter_nonempty_iff, Finset.mem_range, mem_setOf_eq,
      mem_iUnion]
    constructor
    · rintro ⟨j, hj, hLarge⟩
      exact ⟨⟨j, hj⟩, hLarge⟩
    · rintro ⟨j, hLarge⟩
      exact ⟨j, j.isLt, hLarge⟩
  rw [hEq]
  exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_pi_apply (n - j)).abs)

theorem independent_array_revealed_coupling {ι Ω Γ : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace Γ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {B : ℝ} (hMass : ν (truncationSet B) ≠ 0)
    (η : Ω → ι → ℝ)
    (hη : MeasurePreserving η Q (Measure.infinitePi (fun _ : ι => smallCoefficientLaw ν B)))
    (G : Ω → Γ) (hG : Measurable G) :
    let P := (Measure.infinitePi (fun _ : ι => ν)).prod Q
    let X := fun z : (ι → ℝ) × Ω => reconstructArray (truncationSet B) (z.1, η z.2)
    MeasurePreserving X P (Measure.infinitePi (fun _ : ι => ν)) ∧
      IndepFun (fun z => fun i => revealedCoefficient B (X z i)) (fun z => G z.2) P ∧
      ∀ᵐ z ∂P, (fun i => revealedCoefficient B (X z i)) = fun i => revealedCoefficient B (z.1 i) :=
  independent_filled_array_coupling (truncationSet_measurable B) hMass η hη
    (revealedCoefficient B) (revealedCoefficient_measurable B) 0
    (fun _ hx => revealedCoefficient_zero_on_small hx) G hG

end KacFiniteMomentLimitSet
