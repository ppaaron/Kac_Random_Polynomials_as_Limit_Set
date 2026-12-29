import KacChapterSeven.Symmetrization

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- Fatou's lemma in a form that keeps the conclusion in the real atTop filter. -/
theorem integral_to_infty_of_eventual_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (mg : Measurable g) (hg : ∀ x, 0 ≤ g x) (hinf : ¬ Integrable g μ)
    {F : ℕ → Ω → ℝ} (mf : ∀ n, Measurable (F n)) (hi : ∀ n, Integrable (F n) μ)
    (hf : ∀ n x, 0 ≤ F n x) (hb : ∀ x, ∀ᶠ n in atTop, g x ≤ F n x) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop atTop := by
  have htop : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ⊤ := by
    by_contra h
    apply hinf
    refine ⟨mg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hg _)] using lt_top_iff_ne_top.mpr h
  have hl : ⊤ ≤ liminf (fun n => ENNReal.ofReal (∫ x, F n x ∂μ)) atTop := by
    simp_rw [fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hf n))]
    rw [← htop]
    refine le_trans (lintegral_mono (fun x => ?_)) (lintegral_liminf_le
      (fun n => (mf n).ennreal_ofReal))
    exact le_liminf_of_le (by isBoundedDefault)
      ((hb x).mono fun _ hn => ENNReal.ofReal_le_ofReal hn)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (ENNReal.ofReal_lt_top (r := b)) hl)] with n hn
  exact le_of_not_gt fun h => (not_le.mpr hn) (ENNReal.ofReal_le_ofReal h.le)

/-- Appendix C, first display. The cosine inequality gives a positive
multiple of x² for all sufficiently large n separately for each x. -/
theorem scaled_real_char_diverges {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hinf : ¬ Integrable (fun x : ℝ => x ^ 2) μ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ) * (1 - (charFun μ ((√n)⁻¹ * t)).re)) atTop atTop := by
  let c := 2 / π^2 * t^2
  have hc : 0 < c := by unfold c; positivity
  let F (n : ℕ) (x : ℝ) := (n:ℝ) * (1 - Real.cos ((√n)⁻¹ * t * x))
  have hF (n) : Integrable (F n) μ :=
    ((integrable_const _).sub (integrable_cos_mul μ _)).const_mul _
  have hG : ¬ Integrable (fun x : ℝ => c * x^2) μ := by
    intro h
    apply hinf
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h.const_mul c⁻¹
  have hE (x : ℝ) : ∀ᶠ n in atTop, c*x^2 ≤ F n x := by
    have h0 : Tendsto (fun n : ℕ => (√n)⁻¹ * t * x) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const t).mul_const x
    filter_upwards [eventually_gt_atTop (0:ℕ), h0.abs.eventually
      (eventually_lt_nhds (show |(0:ℝ)| < π by simpa using Real.pi_pos))] with n hn hn'
    have hnn : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcos := Real.cos_le_one_sub_mul_cos_sq hn'.le
    calc
      c*x^2 = (n:ℝ) * (2 / π^2 * ((√n)⁻¹ * t * x)^2) := by
        dsimp [c]
        rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hnn.le]
        field_simp
      _ ≤ F n x := mul_le_mul_of_nonneg_left (by linarith only [hcos]) hnn.le
  have hh := integral_to_infty_of_eventual_lower (by fun_prop) (fun _ => by positivity) hG
    (fun n => by unfold F; fun_prop) hF (fun n x => mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.cos_le_one _))) hE
  apply hh.congr
  intro n
  dsimp [F]
  rw [integral_const_mul, integral_sub (integrable_const _) (integrable_cos_mul μ _),
    real_char_integral]
  simp

theorem scaled_squared_modulus_diverges {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hinf : ¬ Integrable (fun x : ℝ => x ^ 2) μ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ) * (1 - ‖charFun μ ((√n)⁻¹ * t)‖^2)) atTop atTop := by
  letI := symLaw_probability μ
  simpa only [symLaw_charFun] using scaled_real_char_diverges (symLaw_infinite hinf) ht

theorem powered_char_tendsto_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hinf : ¬ Integrable (fun x : ℝ => x ^ 2) μ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => charFun μ ((√n)⁻¹ * t) ^ n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hl := (scaled_squared_modulus_diverges hinf ht).atTop_div_const (by norm_num : (0:ℝ) < 2)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl)
  rw [norm_pow]
  let a := ‖charFun μ ((√n)⁻¹ * t)‖
  change a ^ n ≤ Real.exp (-((n:ℝ) * (1 - a^2) / 2))
  rw [show -((n:ℝ) * (1 - a^2) / 2) = (n:ℝ) * ((a^2-1)/2) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) ((show a ≤ (a^2 - 1)/2 + 1 by
    nlinarith [sq_nonneg (a-1)]).trans (Real.add_one_le_exp _)) n

end KacChapterSeven
