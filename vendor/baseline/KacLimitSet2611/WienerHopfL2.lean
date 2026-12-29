import KacLimitSet2611.WienerHopfForm

/-! The actual Wiener--Hopf kernel as a bounded bilinear form and a positive
contraction on real L2. All estimates are uniform in the interval length. -/

open MeasureTheory Set

namespace KacLimitSet2611

theorem whBilinear_congr_ae {μ : Measure ℝ} [SFinite μ] {f f' g g' : ℝ → ℝ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    whBilinear μ f g = whBilinear μ f' g' := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq hf,
    Measure.quasiMeasurePreserving_snd.ae_eq hg] with z hz hz'
  change f z.1 = f' z.1 at hz
  change g z.2 = g' z.2 at hz'
  rw [hz, hz']

/-- Cauchy--Schwarz for the positive kernel form, proved from positivity. -/
theorem whBilinear_sq_le {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (whBilinear μ f g)^2 ≤ whBilinear μ f f * whBilinear μ g g := by
  have hp : ∀ t : ℝ, 0 ≤ whBilinear μ g g * (t*t) +
      (2*whBilinear μ f g)*t + whBilinear μ f f := by
    intro t
    have htg : Integrable (t • g) μ := hg.smul t
    have h := whBilinear_nonneg (hf.add htg)
    rw [whBilinear_add_left hf htg (hf.add htg),
      whBilinear_add_right hf hf htg, whBilinear_smul_left,
      whBilinear_add_right hg hf htg,
      whBilinear_smul_right, whBilinear_smul_right, whBilinear_symm μ g f] at h
    nlinarith
  have hd := discrim_le_zero hp
  dsimp only [discrim] at hd
  nlinarith

theorem integral_sq_L2 (μ : Measure ℝ) (f : Lp ℝ 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem whBilinear_L2_bound (L : ℝ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    ‖whBilinear (whWindowMeasure L) f g‖ ≤ ‖f‖ * ‖g‖ := by
  letI := whWindowMeasure_finite L
  have hf := Lp.memLp f
  have hg := Lp.memLp g
  have hs := whBilinear_sq_le (hf.integrable (by norm_num))
    (hg.integrable (by norm_num))
  obtain ⟨hf0, hf1⟩ := whWindow_quadratic_bounds L hf
  obtain ⟨hg0, hg1⟩ := whWindow_quadratic_bounds L hg
  rw [integral_sq_L2] at hf1 hg1
  have hprod := mul_le_mul hf1 hg1 hg0 (sq_nonneg ‖f‖)
  rw [Real.norm_eq_abs]
  have habs := sq_abs (whBilinear (whWindowMeasure L) f g)
  have hn : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [abs_nonneg (whBilinear (whWindowMeasure L) f g)]

noncomputable def whL2LinearBilinear (L : ℝ) :
    Lp ℝ 2 (whWindowMeasure L) →ₗ[ℝ] Lp ℝ 2 (whWindowMeasure L) →ₗ[ℝ] ℝ := by
  letI := whWindowMeasure_finite L
  refine LinearMap.mk₂ ℝ (fun f g => whBilinear (whWindowMeasure L) f g) ?_ ?_ ?_ ?_
  · intro f g h
    dsimp only
    rw [whBilinear_congr_ae (Lp.coeFn_add f g) Filter.EventuallyEq.rfl]
    exact whBilinear_add_left ((Lp.memLp f).integrable (by norm_num))
      ((Lp.memLp g).integrable (by norm_num)) ((Lp.memLp h).integrable (by norm_num))
  · intro c f g
    dsimp only
    rw [whBilinear_congr_ae (Lp.coeFn_smul c f) Filter.EventuallyEq.rfl]
    exact whBilinear_smul_left _ _ _ _
  · intro f g h
    dsimp only
    rw [whBilinear_congr_ae Filter.EventuallyEq.rfl (Lp.coeFn_add g h)]
    exact whBilinear_add_right ((Lp.memLp f).integrable (by norm_num))
      ((Lp.memLp g).integrable (by norm_num)) ((Lp.memLp h).integrable (by norm_num))
  · intro c f g
    dsimp only
    rw [whBilinear_congr_ae Filter.EventuallyEq.rfl (Lp.coeFn_smul c g)]
    exact whBilinear_smul_right _ _ _ _

noncomputable def whL2Bilinear (L : ℝ) :
    Lp ℝ 2 (whWindowMeasure L) →L[ℝ] Lp ℝ 2 (whWindowMeasure L) →L[ℝ] ℝ :=
  (whL2LinearBilinear L).mkContinuous₂ 1 (fun f g => by
    simpa only [one_mul] using whBilinear_L2_bound L f g)

theorem whL2Bilinear_apply (L : ℝ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    whL2Bilinear L f g = whBilinear (whWindowMeasure L) f g := rfl

/-- Riesz representation of the genuine integral kernel form. -/
noncomputable def whOperator (L : ℝ) :
    Lp ℝ 2 (whWindowMeasure L) →L[ℝ] Lp ℝ 2 (whWindowMeasure L) :=
  InnerProductSpace.continuousLinearMapOfBilin (whL2Bilinear L)

theorem whOperator_inner (L : ℝ) (f g : Lp ℝ 2 (whWindowMeasure L)) :
    inner ℝ (whOperator L f) g = whBilinear (whWindowMeasure L) f g :=
  InnerProductSpace.continuousLinearMapOfBilin_apply (whL2Bilinear L) f g

theorem whOperator_isPositive (L : ℝ) : (whOperator L).IsPositive := by
  letI := whWindowMeasure_finite L
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro f g
    change inner ℝ (whOperator L f) g = inner ℝ f (whOperator L g)
    rw [whOperator_inner, show inner ℝ f (whOperator L g) =
      inner ℝ (whOperator L g) f from real_inner_comm _ _, whOperator_inner]
    exact whBilinear_symm _ _ _
  · intro f
    rw [whOperator_inner]
    exact (whWindow_quadratic_bounds L (Lp.memLp f)).1

theorem whOperator_energy_le (L : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    inner ℝ (whOperator L f) f ≤ ‖f‖^2 := by
  rw [whOperator_inner, ← integral_sq_L2]
  exact (whWindow_quadratic_bounds L (Lp.memLp f)).2

theorem whOperator_isSelfAdjoint (L : ℝ) : IsSelfAdjoint (whOperator L) :=
  (whOperator_isPositive L).isSelfAdjoint

theorem whOperator_norm_apply_le (L : ℝ) (f : Lp ℝ 2 (whWindowMeasure L)) :
    ‖whOperator L f‖ ≤ ‖f‖ := by
  have hb := whBilinear_L2_bound L f (whOperator L f)
  rw [← whOperator_inner, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith [norm_nonneg (whOperator L f), norm_nonneg f]

theorem whOperator_norm_le_one (L : ℝ) : ‖whOperator L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa only [one_mul] using whOperator_norm_apply_le L f

/-- The complementary operator is positive: this is the full statement T_L <= I. -/
theorem whOperator_complement_isPositive (L : ℝ) :
    (1-whOperator L).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro f g
    change inner ℝ (f-whOperator L f) g = inner ℝ f (g-whOperator L g)
    rw [inner_sub_left, inner_sub_right,
      (whOperator_isPositive L).inner_left_eq_inner_right]
  · intro f
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (whOperator_energy_le L f)

end KacLimitSet2611
