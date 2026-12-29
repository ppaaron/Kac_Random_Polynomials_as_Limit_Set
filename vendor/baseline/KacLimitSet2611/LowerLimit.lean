import KacLimitSet2611.RootCounts
import KacLimitSet2611.LiminfAssembly
import KacLimitSet2611.NonzeroCoefficients

/-! Lower-limit assembly with the genuine root-count objects.
The inner strong law and Lindley recurrence remain explicit hypotheses.
Normalization at n=0,1 uses Lean's total division; this does not affect atTop limits. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace KacLimitSet2611

noncomputable def normalizedRootCount (ξ : ℕ → ℝ) (A : Set ℝ) (n : ℕ) : ℝ :=
  (realRootCount (kacPolynomial ξ n) A : ℝ) / Real.log n

theorem normalizedRootCount_nonneg (ξ : ℕ → ℝ) (A : Set ℝ) (n : ℕ) :
    0 ≤ normalizedRootCount ξ A n :=
  div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)

theorem normalizedRootCount_mono (ξ : ℕ → ℝ) {A B : Set ℝ} (hAB : A ⊆ B) (n : ℕ) :
    normalizedRootCount ξ A n ≤ normalizedRootCount ξ B n := by
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
  exact_mod_cast realRootCount_mono (kacPolynomial ξ n) hAB

/-- An inner strong law plus an exterior-root-free subsequence determines both lower limits. -/
theorem lower_limits_of_no_exterior_subsequence {ξ : ℕ → ℝ} {c : ℝ}
    (hinner : Tendsto (normalizedRootCount ξ (Set.Icc (-1) 1)) atTop (𝓝 c))
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hno : ∀ k, ∀ x : ℝ, 1 < |x| → ¬ (kacPolynomial ξ (ν k)).IsRoot x) :
    liminf (normalizedRootCount ξ Set.univ) atTop = c ∧
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 := by
  constructor
  · apply liminf_eq_of_lower_tendsto_subsequence_eq hinner
      (Eventually.of_forall (normalizedRootCount_mono ξ (Set.subset_univ _))) hν
    intro k
    unfold normalizedRootCount
    rw [realRootCount_eq_inner_of_no_exterior (hno k)]
  · apply liminf_eq_zero_of_nonneg_subsequence_zero
      (Eventually.of_forall (normalizedRootCount_nonneg ξ {x | 1 < |x|})) hν
    intro k
    have hzero : realRootCount (kacPolynomial ξ (ν k)) {x | 1 < |x|} = 0 :=
      realRootCount_eq_zero_of_no_roots (A := {x : ℝ | 1 < |x|}) (hno k)
    simp only [normalizedRootCount, hzero, Nat.cast_zero, zero_div]

theorem lower_limits_of_lindley_recurrence {ξ : ℕ → ℝ} {σ c : ℝ}
    (hσ : σ ≠ 0) (hne : ∃ j, ξ j ≠ 0)
    (hrec : ∃ᶠ m in atTop, pairedLindley (fun j => σ * ξ (2 * j + 1))
      (fun j => σ * ξ (2 * j)) (m + 1) = (0, 0))
    (hinner : Tendsto (normalizedRootCount ξ (Set.Icc (-1) 1)) atTop (𝓝 c)) :
    liminf (normalizedRootCount ξ Set.univ) atTop = c ∧
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 := by
  obtain ⟨ν, hν, hprops⟩ := exists_odd_no_exterior_root_subsequence hσ hne hrec
  exact lower_limits_of_no_exterior_subsequence hinner hν (fun k => (hprops k).2.2)

/-- The lower-limit conclusion on one probability-one event, conditional precisely on
the inner strong law and almost-sure recurrence. These two assumptions are not proved here. -/
theorem ae_lower_limits_of_iid_recurrence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} {σ : ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω) ^ 2 ∂μ) = 1) (hσ : σ ≠ 0)
    (hrec : ∀ᵐ ω ∂μ, ∃ᶠ m in atTop,
      pairedLindley (fun j => σ * ξ (2 * j + 1) ω)
        (fun j => σ * ξ (2 * j) ω) (m + 1) = (0, 0))
    (hinner : ∀ᵐ ω ∂μ,
      Tendsto (normalizedRootCount (fun j => ξ j ω) (Set.Icc (-1) 1))
        atTop (𝓝 (1 / Real.pi))) :
    ∀ᵐ ω ∂μ, liminf (normalizedRootCount (fun j => ξ j ω) Set.univ) atTop = 1 / Real.pi ∧
      liminf (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) atTop = 0 := by
  have hne := ae_exists_nonzero_of_iid hmeas hindep hident
    (measure_nonzero_ne_zero_of_integral_sq_eq_one hsecond)
  filter_upwards [hne, hrec, hinner] with ω hω hret hlim
  exact lower_limits_of_lindley_recurrence hσ hω hret hlim

end KacLimitSet2611
