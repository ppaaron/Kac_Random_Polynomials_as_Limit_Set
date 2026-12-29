import KacLimitSet2611.BlockIndependence

/-! Finite higher moments and nonconcentration on affine lines for the actual paired noise.
The Euclidean norm is represented by WithLp 2, separately from the default product norm. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

theorem memLp_pairedNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} {p : ℝ≥0∞}
    (hX : MemLp X p μ) (hY : MemLp Y p μ) (σ : ℝ) :
    MemLp (fun ω => pairedNoise σ (X ω) (Y ω)) p μ := by
  apply memLp_prod_iff.mpr
  exact ⟨(hX.const_mul σ).neg.sub (hY.const_mul σ),
    (hX.const_mul σ).neg.add (hY.const_mul σ)⟩

theorem memLp_euclidean_pairedNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} {p : ℝ≥0∞}
    (hX : MemLp X p μ) (hY : MemLp Y p μ) (σ : ℝ) :
    MemLp (fun ω => WithLp.toLp 2 (pairedNoise σ (X ω) (Y ω))) p μ := by
  apply memLp_prodLp_iff.mpr
  exact ⟨(hX.const_mul σ).neg.sub (hY.const_mul σ),
    (hX.const_mul σ).neg.add (hY.const_mul σ)⟩

/-- Any positive finite coefficient moment transfers to every block, in the Euclidean norm. -/
theorem iid_pairedNoise_finite_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    {p : ℝ} (hp : 0 < p) (hmoment : Integrable (fun ω => |ξ 0 ω| ^ p) μ)
    (σ : ℝ) (n : ℕ) :
    Integrable (fun ω => ‖WithLp.toLp 2 (pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω))‖ ^ p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h0 : MemLp (ξ 0) (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff (hmeas 0).aestronglyMeasurable hp0 hptop).mp
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using hmoment
  have hall (j : ℕ) : MemLp (ξ j) (ENNReal.ofReal p) μ :=
    (hident j).memLp_iff.mpr h0
  have hz := memLp_euclidean_pairedNoise (hall (2*n+1)) (hall (2*n)) σ
  have hi := (integrable_norm_rpow_iff hz.aestronglyMeasurable hp0 hptop).mpr hz
  simpa only [ENNReal.toReal_ofReal hp.le] using hi

theorem linear_combination_ae_constant_imp_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hind : IndepFun X Y μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0)
    (hsX : (∫ ω, (X ω)^2 ∂μ) = 1) (hsY : (∫ ω, (Y ω)^2 ∂μ) = 1)
    {a b c : ℝ} (heq : ∀ᵐ ω ∂μ, a * X ω + b * Y ω = c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hL2 : MemLp (fun ω => a * X ω + b * Y ω) 2 μ :=
    (hX.const_mul a).add (hY.const_mul b)
  have hc := covariance_linear_combinations hX hY hind hmX hmY hsX hsY a b a b
  rw [covariance_self hL2.aemeasurable] at hc
  have hv := variance_congr heq
  have hv0 : variance (fun _ : Ω => c) μ = 0 := by simp [variance, evariance]
  rw [hv, hv0] at hc
  have ha : a = 0 := mul_self_eq_zero.mp (by nlinarith [sq_nonneg b])
  have hb : b = 0 := mul_self_eq_zero.mp (by nlinarith [sq_nonneg a])
  obtain ⟨ω, hω⟩ := heq.exists
  refine ⟨ha, hb, ?_⟩
  simpa only [ha, hb, zero_mul, zero_add, eq_comm] using hω

/-- No nonzero real linear functional of the paired noise is almost surely constant. -/
theorem pairedNoise_no_affine_concentration {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {σ : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0)
    (hsX : (∫ ω, (X ω)^2 ∂μ) = 1) (hsY : (∫ ω, (Y ω)^2 ∂μ) = 1)
    (hσ : σ = -1 ∨ σ = 1) {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ ∀ᵐ ω ∂μ, a * (pairedNoise σ (X ω) (Y ω)).1 +
      b * (pairedNoise σ (X ω) (Y ω)).2 = c := by
  intro heq
  have heq' : ∀ᵐ ω ∂μ, (-(σ * (a+b))) * X ω + (σ * (b-a)) * Y ω = c := by
    filter_upwards [heq] with ω hω
    calc
      _ = a * (pairedNoise σ (X ω) (Y ω)).1 + b * (pairedNoise σ (X ω) (Y ω)).2 := by
        dsimp [pairedNoise]
        ring
      _ = c := hω
  obtain ⟨h1, h2, _⟩ := linear_combination_ae_constant_imp_zero
    (memLp_two_of_second_moment_one hX hsX) (memLp_two_of_second_moment_one hY hsY)
    hind hmX hmY hsX hsY heq'
  rcases hσ with rfl | rfl <;> rcases hab with ha | hb
  all_goals first | apply ha | apply hb
  all_goals nlinarith

theorem pairedNoise_affine_event_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {σ : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0)
    (hsX : (∫ ω, (X ω)^2 ∂μ) = 1) (hsY : (∫ ω, (Y ω)^2 ∂μ) = 1)
    (hσ : σ = -1 ∨ σ = 1) {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    μ {ω | a * (pairedNoise σ (X ω) (Y ω)).1 +
      b * (pairedNoise σ (X ω) (Y ω)).2 = c} < 1 := by
  have hn := pairedNoise_no_affine_concentration hX hY hind hmX hmY hsX hsY hσ hab (c := c)
  have hm : MeasurableSet {ω | a * (pairedNoise σ (X ω) (Y ω)).1 +
      b * (pairedNoise σ (X ω) (Y ω)).2 = c} := by
    apply measurableSet_eq_fun
    · dsimp [pairedNoise]
      fun_prop
    · exact measurable_const
  apply lt_of_le_of_ne (prob_le_one)
  intro heq
  exact hn ((mem_ae_iff_prob_eq_one hm).mpr heq)

end KacLimitSet2611
