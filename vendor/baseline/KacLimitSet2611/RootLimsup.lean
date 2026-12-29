import KacLimitSet2611.LowerLimit
import KacLimitSet2611.PressureCritical
import KacLimitSet2611.IndependentBlockLimsup

/-! Upper-limit assembly using the actual distinct-root counts.
The inner strong law, the stochastic pressure asymptotic and subcritical
block estimates remain hypotheses; the implications below are fully proved. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace KacLimitSet2611

theorem limsup_add_of_tendsto {u v : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 c))
    (hlo : IsBoundedUnder (· ≥ ·) atTop v)
    (hhi : IsBoundedUnder (· ≤ ·) atTop v) :
    limsup (fun n => u n + v n) atTop = c + limsup v atTop := by
  apply le_antisymm
  · simpa only [Pi.add_apply, hu.limsup_eq] using
      limsup_add_le hu.isBoundedUnder_ge hu.isBoundedUnder_le hlo.isCoboundedUnder_le hhi
  · simpa only [Pi.add_apply, hu.liminf_eq, add_comm] using
      le_limsup_add hhi hlo.isCoboundedUnder_le hu.isBoundedUnder_le hu.isBoundedUnder_ge

theorem normalizedRootCount_inner_add_exterior (ξ : ℕ → ℝ) (n : ℕ) :
    normalizedRootCount ξ Set.univ n = normalizedRootCount ξ (Set.Icc (-1) 1) n +
      normalizedRootCount ξ {x | 1 < |x|} n := by
  simp only [normalizedRootCount, realRootCount_inner_add_exterior, Nat.cast_add, add_div]

theorem total_limsup_eq_inner_add_exterior {ξ : ℕ → ℝ} {c : ℝ}
    (hinner : Tendsto (normalizedRootCount ξ (Set.Icc (-1) 1)) atTop (𝓝 c))
    (hbound : IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount ξ {x | 1 < |x|})) :
    limsup (normalizedRootCount ξ Set.univ) atTop =
      c + limsup (normalizedRootCount ξ {x | 1 < |x|}) atTop := by
  have hfun : normalizedRootCount ξ Set.univ = fun n =>
      normalizedRootCount ξ (Set.Icc (-1) 1) n + normalizedRootCount ξ {x | 1 < |x|} n :=
    funext (normalizedRootCount_inner_add_exterior ξ)
  rw [hfun]
  have hlo : IsBoundedUnder (· ≥ ·) atTop (normalizedRootCount ξ {x | 1 < |x|}) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ normalizedRootCount ξ {x | 1 < |x|} n
    exact Eventually.of_forall (normalizedRootCount_nonneg ξ _)
  exact limsup_add_of_tendsto hinner hlo hbound

theorem ae_root_limsup_upper_of_pressure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} {c : ℝ}
    (hcritical : ∀ a : ℝ, c < a → 1 < kacUpperRate a)
    (hint : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ n in atTop, Integrable
      (fun ω => Real.exp (θ*(realRootCount (kacPolynomial (fun j => ξ j ω) n)
        {x | 1 < |x|} : ℝ))) μ)
    (hpressure : ∀ θ : ℝ, 0 ≤ θ → Tendsto (fun n : ℕ =>
      cgf (fun ω => (realRootCount (kacPolynomial (fun j => ξ j ω) n)
        {x | 1 < |x|} : ℝ)) μ θ / Real.log n) atTop (𝓝 (kacPressure θ)))
    (hinner : ∀ᵐ ω ∂μ, Tendsto
      (normalizedRootCount (fun j => ξ j ω) (Set.Icc (-1) 1)) atTop (𝓝 (1/Real.pi))) :
    ∀ᵐ ω ∂μ,
      IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) ∧
      limsup (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) atTop ≤ c ∧
      limsup (normalizedRootCount (fun j => ξ j ω) Set.univ) atTop ≤ 1/Real.pi+c := by
  let X : ℕ → Ω → ℝ := fun n ω =>
    (realRootCount (kacPolynomial (fun j => ξ j ω) n) {x | 1 < |x|} : ℝ)
  have hlo : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 ≤ X n ω / Real.log n :=
    ae_of_all _ (fun ω => Eventually.of_forall (normalizedRootCount_nonneg (fun j => ξ j ω) _))
  have hu := ae_limsup_le_of_pressure_limit hcritical hlo hint hpressure
  have he := ae_eventually_lt_of_pressure_limit
    (hcritical (c+1) (by linarith)) hint hpressure
  filter_upwards [hu, he, hinner] with ω hω heω hiω
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) :=
    ⟨c+1, heω.mono (fun _ hn => hn.le)⟩
  refine ⟨hb, hω, ?_⟩
  rw [total_limsup_eq_inner_add_exterior hiω hb]
  exact add_le_add_right hω _

/-- The concrete critical constant requires no extra critical-rate hypothesis.
The root-count pressure and the inner strong law are still explicit premises. -/
theorem ae_root_limsup_upper_at_critical
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ}
    (hint : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ n in atTop, Integrable
      (fun ω => Real.exp (θ*(realRootCount (kacPolynomial (fun j => ξ j ω) n)
        {x | 1 < |x|} : ℝ))) μ)
    (hpressure : ∀ θ : ℝ, 0 ≤ θ → Tendsto (fun n : ℕ =>
      cgf (fun ω => (realRootCount (kacPolynomial (fun j => ξ j ω) n)
        {x | 1 < |x|} : ℝ)) μ θ / Real.log n) atTop (𝓝 (kacPressure θ)))
    (hinner : ∀ᵐ ω ∂μ, Tendsto
      (normalizedRootCount (fun j => ξ j ω) (Set.Icc (-1) 1)) atTop (𝓝 (1/Real.pi))) :
    ∀ᵐ ω ∂μ,
      IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) ∧
      limsup (normalizedRootCount (fun j => ξ j ω) {x | 1 < |x|}) atTop ≤ kacCriticalLevel ∧
      limsup (normalizedRootCount (fun j => ξ j ω) Set.univ) atTop ≤ 1/Real.pi+kacCriticalLevel :=
  ae_root_limsup_upper_of_pressure (fun _ => one_lt_kacUpperRate_of_critical_lt)
    hint hpressure hinner

end KacLimitSet2611
