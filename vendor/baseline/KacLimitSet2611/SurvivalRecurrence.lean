import KacLimitSet2611.IidRecurrence
import KacLimitSet2611.QuadrantSurvival

/-! The complete probabilistic bridge: quadrant survival divergence gives recurrence.
The analytic survival estimate remains an explicit quantitative premise. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

theorem reflectedWalk_eq_zero_iff_rectangle (Z : ℕ → ℝ × ℝ) (n : ℕ) :
    reflectedWalk Z n = (0,0) ↔
      (reflectedWalk Z n).1 ≤ 0 ∧ (reflectedWalk Z n).2 ≤ 0 := by
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1,h2⟩
    exact Prod.ext (le_antisymm h1 (lindley_nonneg _ n))
      (le_antisymm h2 (lindley_nonneg _ n))

theorem iid_reflectedWalk_return_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hi : iIndepFun Z μ) (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (n : ℕ) :
    μ {ω | reflectedWalk (fun j => Z j ω) n = (0,0)} =
      μ {ω | quadrantSurvival (fun j => Z j ω) (0,0) n} := by
  simp_rw [reflectedWalk_eq_zero_iff_rectangle]
  exact iid_reflectedWalk_rectangle_probability hi hid (0,0) n

/-- An exact analytic characterization, including noise laws with atoms on the axes. -/
theorem iid_reflectedWalk_recurrence_iff_survival_diverges {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) :
    (∀ᵐ ω ∂μ, ∃ᶠ n in atTop, reflectedWalk (fun j => Z j ω) n = (0,0)) ↔
      ∑' n, μ {ω | quadrantSurvival (fun j => Z j ω) (0,0) n} = ⊤ := by
  rw [iid_reflectedWalk_recurrence_iff hm hi hid]
  simp_rw [iid_reflectedWalk_return_probability hi hid]

theorem iid_reflectedWalk_reset_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (r : ℝ) (n : ℕ) :
    μ {ω | (reflectedWalk (fun j => Z j ω) n).1 ≤ r ∧
      (reflectedWalk (fun j => Z j ω) n).2 ≤ r} *
      μ {ω | r ≤ (Z 0 ω).1 ∧ r ≤ (Z 0 ω).2} ≤
    μ {ω | reflectedWalk (fun j => Z j ω) (n+1) = (0,0)} := by
  have hnext := (indep_reflectedWalk_tail hm hi n).comp measurable_id (measurable_pi_apply 0)
  change IndepFun (fun ω => reflectedWalk (fun j => Z j ω) n) (Z n) μ at hnext
  have hs : MeasurableSet {z : ℝ × ℝ | r ≤ z.1 ∧ r ≤ z.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have heq := (hid n).measure_mem_eq hs
  simp only [Set.preimage_setOf_eq] at heq
  rw [← heq]
  have h := reset_probability_lower_bound hnext r
  simpa only [reflectedWalk_step] using h

theorem ae_reflectedWalk_recurrent_of_survival_divergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) {r : ℝ}
    (hp : 0 < μ {ω | r ≤ (Z 0 ω).1 ∧ r ≤ (Z 0 ω).2})
    (hdiv : ∑' n, μ {ω | quadrantSurvival (fun j => Z j ω) (r,r) n} = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, reflectedWalk (fun j => Z j ω) n = (0,0) := by
  have hrect : ∑' n, μ {ω | (reflectedWalk (fun j => Z j ω) n).1 ≤ r ∧
      (reflectedWalk (fun j => Z j ω) n).2 ≤ r} = ⊤ := by
    simpa only [iid_reflectedWalk_rectangle_probability hi hid (r,r)] using hdiv
  have hshift := tsum_returns_eq_top_of_reset_bound hp
    (iid_reflectedWalk_reset_bound hm hi hid r) hrect
  apply ae_reflectedWalk_recurrent_of_divergent_returns hm hi hid
  have hle := ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
    (fun n => μ {ω | reflectedWalk (fun j => Z j ω) n = (0,0)})
  rw [hshift] at hle
  exact top_le_iff.mp hle

/-- Open-quadrant estimates suffice; no probability-zero boundary assumption is needed. -/
theorem ae_reflectedWalk_recurrent_of_open_survival_divergence {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℝ × ℝ} (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) {r : ℝ}
    (hp : 0 < μ {ω | r ≤ (Z 0 ω).1 ∧ r ≤ (Z 0 ω).2})
    (hdiv : ∑' n, μ {ω | openQuadrantSurvival (fun j => Z j ω) (r,r) n} = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, reflectedWalk (fun j => Z j ω) n = (0,0) := by
  apply ae_reflectedWalk_recurrent_of_survival_divergence hm hi hid hp
  have hle : (∑' n, μ {ω | openQuadrantSurvival (fun j => Z j ω) (r,r) n}) ≤
      ∑' n, μ {ω | quadrantSurvival (fun j => Z j ω) (r,r) n} := by
    apply ENNReal.tsum_le_tsum
    intro n
    apply measure_mono
    intro ω hω k hk
    exact ⟨(hω k hk).1.le, (hω k hk).2.le⟩
  rw [hdiv] at hle
  exact top_le_iff.mp hle

theorem ae_pairedLindley_recurrent_of_open_survival_divergence {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ) (σ : ℝ) {r : ℝ}
    (hp : 0 < μ {ω | r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
      r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2})
    (hdiv : ∑' n, μ {ω | openQuadrantSurvival
      (fun j => pairedNoise σ (ξ (2*j+1) ω) (ξ (2*j) ω)) (r,r) n} = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ m in atTop, pairedLindley (fun j => σ * ξ (2*j+1) ω)
      (fun j => σ * ξ (2*j) ω) (m+1) = (0,0) := by
  let Z : ℕ → Ω → ℝ × ℝ := fun j ω => pairedNoise σ (ξ (2*j+1) ω) (ξ (2*j) ω)
  have hmZ (j : ℕ) : Measurable (Z j) :=
    (measurable_pairedNoise_map σ).comp (measurable_coefficientBlock hm j)
  have hrec := ae_reflectedWalk_recurrent_of_open_survival_divergence hmZ
    (iIndepFun_pairedNoise hm hi σ) (fun j => identDistrib_pairedNoise hi hid σ j 0) hp hdiv
  filter_upwards [hrec] with ω hω
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, hret⟩ := frequently_atTop.mp hω (N+1)
  refine ⟨n-1, by omega, ?_⟩
  have heq : n-1+1 = n := by omega
  rw [heq, ← reflectedWalk_pairedNoise (fun j => ξ j ω) σ n]
  exact hret

/-- The closed-origin criterion applies also to four-axis Rademacher noise. -/
theorem ae_pairedLindley_recurrent_of_closed_survival_divergence {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ) (σ : ℝ)
    (hdiv : ∑' n, μ {ω | quadrantSurvival
      (fun j => pairedNoise σ (ξ (2*j+1) ω) (ξ (2*j) ω)) (0,0) n} = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ m in atTop, pairedLindley (fun j => σ * ξ (2*j+1) ω)
      (fun j => σ * ξ (2*j) ω) (m+1) = (0,0) := by
  apply ae_pairedLindley_recurrent_of_divergent_returns hm hi hid σ
  have hp (n : ℕ) := iid_reflectedWalk_return_probability
    (iIndepFun_pairedNoise hm hi σ) (fun j => identDistrib_pairedNoise hi hid σ j 0) n
  have hW (ω : Ω) (n : ℕ) := reflectedWalk_pairedNoise (fun j => ξ j ω) σ n
  simp only [hW] at hp
  simpa only [hp] using hdiv

end KacLimitSet2611
