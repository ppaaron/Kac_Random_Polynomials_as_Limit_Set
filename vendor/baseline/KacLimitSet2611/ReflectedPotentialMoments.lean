import KacLimitSet2611.ReflectedRadialPotential
import KacLimitSet2611.NoiseConditions

/-! The first and second moments that cancel in the drift of the radial potential. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

theorem integrable_lindleyRadius {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ × ℝ} (hW : MemLp W 2 μ) :
    Integrable (fun ω => lindleyRadius (W ω)) μ := by
  obtain ⟨h1,h2⟩ := memLp_prod_iff.mp hW
  exact (integrable_const _).add (h1.integrable_sq.add h2.integrable_sq)

theorem integrable_lindleyPotential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ × ℝ} (hW : MemLp W 2 μ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun ω => lindleyPotential a (W ω)) μ := by
  refine (integrable_lindleyRadius hW).mono' ?_ (ae_of_all _ fun ω => ?_)
  · exact (measurable_lindleyPotential a).comp_aemeasurable hW.aemeasurable |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (lindleyPotential_nonneg ha _)]
    exact lindleyPotential_le_radius a _

theorem memLp_reflectedNoiseStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W Z : Ω → ℝ × ℝ} (hW : MemLp W 2 μ) (hZ : MemLp Z 2 μ) :
    MemLp (fun ω => reflectedNoiseStep (W ω) (Z ω)) 2 μ := by
  have h := hW.sub hZ
  obtain ⟨h1,h2⟩ := memLp_prod_iff.mp h
  apply memLp_prod_iff.mpr
  have hclip {f : Ω → ℝ} (hf : MemLp f 2 μ) : MemLp (fun ω => max 0 (f ω)) 2 μ :=
    hf.norm.mono' ((continuous_const.max continuous_id).measurable.comp_aemeasurable
      hf.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        simpa only [Real.norm_eq_abs] using (max_le (abs_nonneg (f ω)) (le_abs_self (f ω))))
  exact ⟨hclip h1, hclip h2⟩

theorem isotropic_moment_expansion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ × ℝ} (hZ : MemLp Z 2 μ) (κ : ℝ)
    (hmean1 : (∫ ω, (Z ω).1 ∂μ) = 0) (hmean2 : (∫ ω, (Z ω).2 ∂μ) = 0)
    (hvar1 : (∫ ω, (Z ω).1^2 ∂μ) = κ) (hvar2 : (∫ ω, (Z ω).2^2 ∂μ) = κ)
    (hmix : (∫ ω, (Z ω).1*(Z ω).2 ∂μ) = 0) (w : ℝ × ℝ) :
    Integrable (fun ω => pairDot w (Z ω)) μ ∧
      Integrable (fun ω => pairSqLength (Z ω)) μ ∧
      Integrable (fun ω => (pairDot w (Z ω))^2) μ ∧
      (∫ ω, pairDot w (Z ω) ∂μ) = 0 ∧ (∫ ω, pairSqLength (Z ω) ∂μ) = 2*κ ∧
      (∫ ω, (pairDot w (Z ω))^2 ∂μ) = κ*pairSqLength w := by
  obtain ⟨h1,h2⟩ := memLp_prod_iff.mp hZ
  have hdot := (h1.const_mul w.1).add (h2.const_mul w.2)
  refine ⟨hdot.integrable (by norm_num), h1.integrable_sq.add h2.integrable_sq,
    hdot.integrable_sq, ?_, ?_, ?_⟩
  · exact integral_linear_combination_zero (h1.integrable (by norm_num))
      (h2.integrable (by norm_num)) hmean1 hmean2 _ _
  · unfold pairSqLength
    rw [integral_add h1.integrable_sq h2.integrable_sq,hvar1,hvar2]
    ring
  · have heq : (fun ω => pairDot w (Z ω)^2) = fun ω =>
        w.1^2*(Z ω).1^2 + w.2^2*(Z ω).2^2 + (2*w.1*w.2)*((Z ω).1*(Z ω).2) := by
      funext ω
      unfold pairDot
      ring
    have hi1 := h1.integrable_sq.const_mul (w.1^2)
    have hi2 := h2.integrable_sq.const_mul (w.2^2)
    have hi12 := (h1.integrable_mul h2).const_mul (2*w.1*w.2)
    have hi12' : Integrable (fun ω => (2*w.1*w.2)*((Z ω).1*(Z ω).2)) μ := hi12
    have hiSum : Integrable (fun ω => w.1^2*(Z ω).1^2+w.2^2*(Z ω).2^2) μ := hi1.add hi2
    rw [heq,integral_add hiSum hi12',integral_add hi1 hi2,
      integral_const_mul,integral_const_mul,integral_const_mul,hvar1,hvar2,hmix]
    unfold pairSqLength
    ring

theorem pairedNoise_raw_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {σ : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0)
    (hsX : (∫ ω, (X ω)^2 ∂μ) = 1) (hsY : (∫ ω, (Y ω)^2 ∂μ) = 1)
    (hσ : σ = -1 ∨ σ = 1) :
    let Z := fun ω => pairedNoise σ (X ω) (Y ω)
    MemLp Z 2 μ ∧ (∫ ω, (Z ω).1 ∂μ) = 0 ∧ (∫ ω, (Z ω).2 ∂μ) = 0 ∧
    (∫ ω, (Z ω).1^2 ∂μ) = 2 ∧ (∫ ω, (Z ω).2^2 ∂μ) = 2 ∧
    (∫ ω, (Z ω).1*(Z ω).2 ∂μ) = 0 := by
  dsimp only
  have hz := memLp_pairedNoise (memLp_two_of_second_moment_one hX hsX)
    (memLp_two_of_second_moment_one hY hsY) σ
  obtain ⟨h1,h2⟩ := memLp_prod_iff.mp hz
  obtain ⟨hm1,hm2,hc1,hc2,hc12⟩ := pairedNoise_moments hX hY hind hmX hmY hsX hsY hσ
  rw [covariance_eq_sub h1 h1,hm1,mul_zero,sub_zero] at hc1
  rw [covariance_eq_sub h2 h2,hm2,mul_zero,sub_zero] at hc2
  rw [covariance_eq_sub h1 h2,hm1,hm2,mul_zero,sub_zero] at hc12
  exact ⟨hz,hm1,hm2,by simpa only [pow_two] using hc1,
    by simpa only [pow_two] using hc2,hc12⟩

end KacLimitSet2611

