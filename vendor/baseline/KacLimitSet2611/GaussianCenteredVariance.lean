import KacLimitSet2611.GaussianPairIntensityDecay
import KacLimitSet2611.GaussianHammersleyMoments
import KacLimitSet2611.GaussianCenteredPartition
import KacLimitSet2611.GaussianFirstMoment
import KacLimitSet2611.WienerHopfDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Factorial.Cast

/-! A linear variance bound for the zero count on a centered interval. -/
open MeasureTheory Set ProbabilityTheory

namespace KacLimitSet2611

private theorem integrated_sech_pair_le {L : ℝ} (hL : 0 ≤ L) :
    (∫ u in Icc (0 : Fin 2 → ℝ) (fun _ => L), sechCovariance (u 1) (u 0)) ≤ Real.pi*L := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  let S := Icc (0 : ℝ) L
  let f (p : ℝ × ℝ) := whDensity (p.2-p.1)
  have hc : Continuous f := continuous_whDensity.comp (continuous_snd.sub continuous_fst)
  have hpre : e ⁻¹' (S ×ˢ S) = Icc (0 : Fin 2 → ℝ) (fun _ => L) := by
    ext u
    change (u 0 ∈ S ∧ u 1 ∈ S) ↔ _
    simp only [S,mem_Icc,Pi.le_def,Pi.zero_apply,Fin.forall_fin_two]
    tauto
  have hmap := e.measurableEmbedding.setIntegral_map (μ := volume) f (S ×ˢ S)
  rw [hpre,(volume_preserving_piFinTwo (fun _ => ℝ)).map_eq] at hmap
  have hf : IntegrableOn f (S ×ˢ S) ((volume : Measure ℝ).prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf' : Integrable f (((volume : Measure ℝ).restrict S).prod (volume.restrict S)) := by
    rwa [Measure.prod_restrict]
  have h : (∫ u in Icc (0 : Fin 2 → ℝ) (fun _ => L), whDensity (u 1-u 0)) ≤ L := by
    change (∫ u in Icc (0 : Fin 2 → ℝ) (fun _ => L), f (e u)) ≤ L
    rw [←hmap]
    change (∫ p in S ×ˢ S, f p ∂(volume : Measure ℝ).prod volume) ≤ L
    rw [setIntegral_prod f hf]
    calc
      _ ≤ ∫ x in S, (1:ℝ) := integral_mono hf'.integral_prod_left (integrable_const _) (fun x => by
        simpa only [f,whDensity_sub_comm _ x] using whDensity_row_mass_le_one x S)
      _ = L := by simp [S,Real.volume_Icc,hL,measureReal_def]
  have he (u : Fin 2 → ℝ) :
      sechCovariance (u 1) (u 0) = Real.pi*whDensity (u 1-u 0) := by
    unfold sechCovariance whDensity
    field_simp [Real.pi_ne_zero]
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

private theorem integrated_order_two_le {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (h : ∀ u : Fin 2 → ℝ,
      |gaussianHammersleyIntensity u-(1/Real.pi)^2|≤C*sechCovariance (u 1) (u 0)) :
    (∫ u in Icc (0 : Fin 2 → ℝ) (fun _ => L), gaussianHammersleyIntensity u) ≤
      (L/Real.pi)^2 + C*Real.pi*L := by
  let S := Icc (0 : Fin 2 → ℝ) (fun _ => L)
  haveI : IsFiniteMeasure ((volume : Measure (Fin 2 → ℝ)).restrict S) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc : IsCompact S).measure_ne_top
  have hi : IntegrableOn (fun u : Fin 2 → ℝ => C*sechCovariance (u 1) (u 0)) S volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold sechCovariance
    exact (continuous_const.mul ((Real.continuous_cosh.comp
      ((continuous_apply 1).sub (continuous_apply 0))).inv₀ (fun _ => (Real.cosh_pos _).ne'))).continuousOn
  have hv : (volume : Measure (Fin 2 → ℝ)).real S=L^2 := by
    change (volume (Icc (fun _ : Fin 2 => (0:ℝ)) (fun _ => L))).toReal=L^2
    rw [Real.volume_Icc_pi_toReal (fun _ => hL.le)]
    simp
  change (∫ u in S, gaussianHammersleyIntensity u) ≤ _
  calc
    _ ≤ ∫ u in S, (1/Real.pi)^2 + C*sechCovariance (u 1) (u 0) := by
      refine integral_mono (integrableOn_gaussianHammersleyIntensity_closedWindow hL 2)
        ((integrable_const _).add hi) (fun u => ?_)
      linarith only [(le_abs_self _).trans (h u)]
    _ = L^2*(1/Real.pi)^2 + C*(∫ u in S, sechCovariance (u 1) (u 0)) := by
      rw [integral_add (integrable_const _) hi,integral_const,measureReal_restrict_apply_univ,
        hv,smul_eq_mul,integral_const_mul]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (integrated_sech_pair_le hL.le) hC
      change C * (∫ u in S, sechCovariance (u 1) (u 0)) ≤ _ at hh
      rw [show L^2*(1/Real.pi)^2=(L/Real.pi)^2 by ring,mul_assoc C Real.pi]
      exact add_le_add_right hh _

private theorem gaussian_centered_count_square_integral {L : ℝ} (hL : 0 < L) :
    Integrable (fun ω => (gaussianCenteredZeroCount L ω-L/Real.pi)^2) gaussianCoefficientMeasure ∧
    (∫ ω, (gaussianCenteredZeroCount L ω-L/Real.pi)^2 ∂gaussianCoefficientMeasure) =
      (∫ ω, (gaussianZeroCount L ω)^2 ∂gaussianCoefficientMeasure)-(L/Real.pi)^2 := by
  let f (k : ℕ) : ℝ := ((k:ℝ)-L/Real.pi)^2
  let A := gaussianIntervalZeroCount (-(L/2)) (L/2)
  let B := gaussianIntervalZeroCount 0 L
  have hA : Measurable A := measurable_gaussianIntervalZeroCount _ _
  have hB : Measurable B := measurable_gaussianIntervalZeroCount _ _
  have hf : Measurable f := Measurable.of_discrete
  have hm : Measure.map A gaussianCoefficientMeasure=Measure.map B gaussianCoefficientMeasure := by
    simpa only [A,B,show L/2- -(L/2)=L by ring] using
      gaussianIntervalZeroCount_map_eq_length (show -(L/2)<L/2 by linarith)
  have h₁ : Integrable (gaussianZeroCount L) gaussianCoefficientMeasure := by
    simpa only [pow_one] using integrable_gaussianZeroCount_nat_pow L 1
  have h₂ := integrable_gaussianZeroCount_nat_pow L 2
  have hlin := h₁.const_mul (2*(L/Real.pi))
  have he (ω : ℕ → ℝ) : f (B ω) =
      (gaussianZeroCount L ω)^2 - 2*(L/Real.pi)*gaussianZeroCount L ω+(L/Real.pi)^2 := by
    change (gaussianZeroCount L ω-L/Real.pi)^2 = _
    ring
  have hi : Integrable (fun ω => f (B ω)) gaussianCoefficientMeasure := by
    simp_rw [he]
    exact (h₂.sub hlin).add (integrable_const _)
  constructor
  · change Integrable (f ∘ A) _
    rw [←integrable_map_measure hf.aestronglyMeasurable hA.aemeasurable,hm,
      integrable_map_measure hf.aestronglyMeasurable hB.aemeasurable]
    exact hi
  · change (∫ ω, f (A ω) ∂gaussianCoefficientMeasure) = _
    rw [←integral_map hA.aemeasurable hf.aestronglyMeasurable,hm,
      integral_map hB.aemeasurable hf.aestronglyMeasurable]
    simp_rw [he]
    rw [integral_add
      (show Integrable (fun ω => gaussianZeroCount L ω ^ 2 - 2*(L/Real.pi)*gaussianZeroCount L ω)
        gaussianCoefficientMeasure from h₂.sub hlin) (integrable_const _),
      integral_sub h₂ hlin,integral_const_mul,integral_gaussianZeroCount_eq_length_div_pi hL,integral_const]
    simp only [probReal_univ,one_smul]
    ring

theorem exists_gaussianCenteredZeroCount_linear_variance :
    ∃ C ≥ (0 : ℝ), ∀ L > (0 : ℝ),
      Integrable (fun ω => (gaussianCenteredZeroCount L ω-L/Real.pi)^2) gaussianCoefficientMeasure ∧
      (∫ ω, (gaussianCenteredZeroCount L ω-L/Real.pi)^2 ∂gaussianCoefficientMeasure) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := exists_gaussianHammersleyIntensity_order_two_decay
  refine ⟨C*Real.pi+1/Real.pi, by positivity, fun L hL => ?_⟩
  obtain ⟨hi,he⟩ := gaussian_centered_count_square_integral hL
  refine ⟨hi, ?_⟩
  have hsq (ω : ℕ → ℝ) : (gaussianZeroCount L ω)^2 =
      ((gaussianIntervalZeroCount 0 L ω).descFactorial 2 : ℝ)+gaussianZeroCount L ω := by
    rw [Nat.cast_descFactorial_two]
    simp only [gaussianZeroCount]
    ring
  rw [he]
  simp_rw [hsq]
  rw [integral_add (integrable_gaussianZeroCount_descFactorial L 2)
      (by simpa only [pow_one] using integrable_gaussianZeroCount_nat_pow L 1),
    gaussian_factorialMoment_eq_hammersleyIntensity hL 2,
    integral_gaussianZeroCount_eq_length_div_pi hL]
  linarith only [integrated_order_two_le hL hC h, show L/Real.pi=(1/Real.pi)*L by ring,
    add_mul (C*Real.pi) (1/Real.pi) L]

end KacLimitSet2611
