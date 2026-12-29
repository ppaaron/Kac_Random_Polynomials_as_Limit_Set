import KacLimitSet2611.ConstantMagnitude
import KacLimitSet2611.NonconstantMagnitude
import KacLimitSet2611.RademacherIncrements

/-! Both coefficient-law branches for one infinite iid sequence.
In the nonconstant branch one deterministic sign works for every odd/even block. -/

open MeasureTheory ProbabilityTheory Filter

namespace KacLimitSet2611

theorem iid_constant_magnitude_sign_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n))
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : (∫ ω, ξ 0 ω ∂μ) = 0) (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hmag : ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r) :
    (∀ᵐ ω ∂μ, ∀ n, ξ n ω = 1 ∨ ξ n ω = -1) ∧
      ∀ n, μ.real {ω | ξ n ω = 1} = 1 / 2 ∧ μ.real {ω | ξ n ω = -1} = 1 / 2 := by
  obtain ⟨hpm, hp, hn⟩ := symmetric_sign_law_of_constant_magnitude (hmeas 0) hmean hsecond hmag
  have hm : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} :=
    (measurableSet_singleton 1).union (measurableSet_singleton (-1))
  constructor
  · exact ae_all_iff.mpr (fun n => (hident n).symm.ae_snd hm hpm)
  · intro n
    have hplus := congrArg ENNReal.toReal ((hident n).measure_mem_eq (measurableSet_singleton 1))
    have hminus := congrArg ENNReal.toReal ((hident n).measure_mem_eq (measurableSet_singleton (-1)))
    change μ.real {ω | ξ n ω = 1} = μ.real {ω | ξ 0 ω = 1} at hplus
    change μ.real {ω | ξ n ω = -1} = μ.real {ω | ξ 0 ω = -1} at hminus
    exact ⟨hplus.trans hp, hminus.trans hn⟩

theorem iid_nonconstant_fixed_sign {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ ∀ n,
      0 < μ {ω | 0 < -(σ * ξ (2*n+1) ω) - σ * ξ (2*n) ω ∧
        0 < -(σ * ξ (2*n+1) ω) + σ * ξ (2*n) ω} := by
  have hind01 : IndepFun (ξ 0) (ξ 1) μ := hindep.indepFun (by omega)
  obtain ⟨σ, hσ, hpos⟩ := exists_sign_positive_quadrant (hmeas 0) hind01 (hident 1).symm
    hsecond hnonconst
  refine ⟨σ, hσ, ?_⟩
  intro n
  have hpairs := (hident (2*n+1)).prodMk ((hident (2*n)).trans (hident 1).symm)
    (hindep.indepFun (by omega : 2*n+1 ≠ 2*n)) hind01
  have hs : MeasurableSet {p : ℝ × ℝ |
      0 < -(σ * p.1) - σ * p.2 ∧ 0 < -(σ * p.1) + σ * p.2} := by
    have hm1 : Measurable (fun p : ℝ × ℝ => -(σ * p.1) - σ * p.2) := by fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ => -(σ * p.1) + σ * p.2) := by fun_prop
    exact (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 : ℝ))) hm1).inter
      (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 : ℝ))) hm2)
  have he := hpairs.measure_mem_eq hs
  simp only [Set.preimage_setOf_eq] at he
  rw [he]
  exact hpos

theorem iid_constant_magnitude_four_axis_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : (∫ ω, ξ 0 ω ∂μ) = 0) (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hmag : ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r) : ∀ n,
    μ.real {ω | pairedIncrement (ξ (2*n+1) ω) (ξ (2*n) ω) = (2, 0)} = 1 / 4 ∧
    μ.real {ω | pairedIncrement (ξ (2*n+1) ω) (ξ (2*n) ω) = (-2, 0)} = 1 / 4 ∧
    μ.real {ω | pairedIncrement (ξ (2*n+1) ω) (ξ (2*n) ω) = (0, 2)} = 1 / 4 ∧
    μ.real {ω | pairedIncrement (ξ (2*n+1) ω) (ξ (2*n) ω) = (0, -2)} = 1 / 4 := by
  have hlaw := (iid_constant_magnitude_sign_law hmeas hident hmean hsecond hmag).2
  intro n
  exact four_axis_masses (hindep.indepFun (by omega : 2*n+1 ≠ 2*n)) (hlaw _) (hlaw _)

end KacLimitSet2611
