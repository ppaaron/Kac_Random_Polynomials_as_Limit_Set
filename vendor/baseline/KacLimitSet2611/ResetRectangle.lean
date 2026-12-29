import KacLimitSet2611.LindleyTransition
import KacLimitSet2611.IidCoefficientBranches

/-! A fixed positive-probability noise event resets every point in a small rectangle.
The resulting visit-probability bounds apply to the actual paired Lindley process. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

theorem exists_positive_reset_threshold {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ × ℝ}
    (hpos : 0 < μ {ω | 0 < (Z ω).1 ∧ 0 < (Z ω).2}) :
    ∃ r : ℝ, 0 < r ∧ 0 < μ {ω | r ≤ (Z ω).1 ∧ r ≤ (Z ω).2} := by
  let S : ℕ → Set Ω := fun k => {ω | 1 / ((k : ℝ)+1) ≤ (Z ω).1 ∧
    1 / ((k : ℝ)+1) ≤ (Z ω).2}
  have hsub : {ω | 0 < (Z ω).1 ∧ 0 < (Z ω).2} ⊆ ⋃ k, S k := by
    intro ω hω
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hω.1 hω.2)
    exact Set.mem_iUnion.mpr ⟨k, (lt_min_iff.mp hk).1.le, (lt_min_iff.mp hk).2.le⟩
  have hn : μ (⋃ k, S k) ≠ 0 := (lt_of_lt_of_le hpos (measure_mono hsub)).ne'
  obtain ⟨k, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null hn
  exact ⟨1 / ((k : ℝ)+1), by positivity, hk⟩

theorem reflectedNoiseStep_eq_zero_of_bounds {w z : ℝ × ℝ} {r : ℝ}
    (hw : w.1 ≤ r ∧ w.2 ≤ r) (hz : r ≤ z.1 ∧ r ≤ z.2) :
    reflectedNoiseStep w z = (0, 0) := by
  apply Prod.ext
  · exact max_eq_left (sub_nonpos.mpr (hw.1.trans hz.1))
  · exact max_eq_left (sub_nonpos.mpr (hw.2.trans hz.2))

theorem reset_probability_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W Z : Ω → ℝ × ℝ} (hind : IndepFun W Z μ) (r : ℝ) :
    μ {ω | (W ω).1 ≤ r ∧ (W ω).2 ≤ r} * μ {ω | r ≤ (Z ω).1 ∧ r ≤ (Z ω).2} ≤
      μ {ω | reflectedNoiseStep (W ω) (Z ω) = (0, 0)} := by
  have hW : MeasurableSet {w : ℝ × ℝ | w.1 ≤ r ∧ w.2 ≤ r} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  have hZ : MeasurableSet {z : ℝ × ℝ | r ≤ z.1 ∧ r ≤ z.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have heq := hind.measure_inter_preimage_eq_mul _ _ hW hZ
  simp only [Set.preimage_setOf_eq] at heq
  rw [← heq]
  apply measure_mono
  intro ω hω
  exact reflectedNoiseStep_eq_zero_of_bounds hω.1 hω.2

theorem pairedLindley_reset_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (σ r : ℝ) (n : ℕ) :
    μ {ω | (pairedHistory ξ σ n ω (Fin.last n)).1 ≤ r ∧
      (pairedHistory ξ σ n ω (Fin.last n)).2 ≤ r} *
      μ {ω | r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
        r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2} ≤
    μ {ω | pairedLindley (fun j => σ * ξ (2*j+1) ω)
      (fun j => σ * ξ (2*j) ω) (n+1) = (0,0)} := by
  have hZ : MeasurableSet {z : ℝ × ℝ | r ≤ z.1 ∧ r ≤ z.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have heq := (identDistrib_pairedNoise hindep hident σ n 0).measure_mem_eq hZ
  simp only [Set.preimage_setOf_eq, Nat.mul_zero, Nat.zero_add] at heq
  rw [← heq]
  have hbound := reset_probability_lower_bound
    (indep_pairedNoise_state hmeas hindep σ n).symm r
  convert hbound using 1
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  rw [pairedLindley_step_eq_reflectedNoise (fun j => ξ j ω) σ n]

/-- One deterministic sign and one positive reset threshold work at every time. -/
theorem iid_nonconstant_uniform_reset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω)^2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = r) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ ∃ r : ℝ, 0 < r ∧
      0 < μ {ω | r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
        r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2} ∧ ∀ n,
    μ {ω | (pairedHistory ξ σ n ω (Fin.last n)).1 ≤ r ∧
      (pairedHistory ξ σ n ω (Fin.last n)).2 ≤ r} *
      μ {ω | r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
        r ≤ (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2} ≤
    μ {ω | pairedLindley (fun j => σ * ξ (2*j+1) ω)
      (fun j => σ * ξ (2*j) ω) (n+1) = (0,0)} := by
  obtain ⟨σ, hσ, hpos⟩ := iid_nonconstant_fixed_sign hmeas hindep hident hsecond hnonconst
  have hpos0 : 0 < μ {ω | 0 < (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).1 ∧
      0 < (pairedNoise σ (ξ 1 ω) (ξ 0 ω)).2} := by
    simpa only [pairedNoise, Nat.mul_zero, Nat.zero_add] using hpos 0
  obtain ⟨r, hr, hp⟩ := exists_positive_reset_threshold hpos0
  exact ⟨σ, hσ, r, hr, hp, pairedLindley_reset_probability_bound hmeas hindep hident σ r⟩

/-- Divergent rectangle-visit sums force divergent origin-visit sums under a positive reset bound. -/
theorem tsum_returns_eq_top_of_reset_bound {a b : ℕ → ℝ≥0∞} {p : ℝ≥0∞}
    (hp : 0 < p) (hbound : ∀ n, a n * p ≤ b n) (hdiv : ∑' n, a n = ⊤) :
    ∑' n, b n = ⊤ := by
  have h := ENNReal.tsum_le_tsum hbound
  rw [ENNReal.tsum_mul_right, hdiv, ENNReal.top_mul hp.ne'] at h
  exact top_le_iff.mp h

end KacLimitSet2611
