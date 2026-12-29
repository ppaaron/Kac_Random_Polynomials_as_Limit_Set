import KacLimitSet2611.GaussianVectorCovariance
import KacLimitSet2611.GaussianIncrementJet
import KacLimitSet2611.GaussianSignChangeLimit

/-! The simultaneous small-interval sign-change probability of the actual Gaussian process. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix WithLp
open scoped ENNReal BigOperators Topology

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gaussianSimultaneousSignChange (u h : ι → ℝ) : Set (ℕ → ℝ) :=
  {ω | ∀ i, gaussianRegularProcess (u i) ω * gaussianRegularProcess (u i+h i) ω < 0}

theorem gaussianSimultaneousSignChange_scaled_eq (u h : ι → ℝ) (hpos : ∀ i, 0 < h i)
    (hpd : (gaussianIncrementJetCovariance u h).PosDef) :
    ENNReal.ofReal ((∏ i, h i)⁻¹) *
        gaussianCoefficientMeasure (gaussianSimultaneousSignChange u h) =
      gaussianSignChangeIntegral (gaussianIncrementJetCovariance u h) h := by
  let X (ω : ℕ → ℝ) (i : ι ⊕ ι) := gaussianIncrementJet u h i ω
  let C := gaussianIncrementJetCovariance u h
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  let D := signChangeBox h
  have hD : MeasurableSet D := measurableSet_signChangeBox h
  have hpre : MeasurableSet (e ⁻¹' D) := e.measurable hD
  have hLaw : gaussianCoefficientMeasure.map X =
      (volume : Measure ((ι ⊕ ι) → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x)) :=
    (gaussian_centered_vector_map_eq_multivariate (gaussianIncrementJet_hasGaussianLaw u h)
      (gaussianIncrementJet_mean u h) hpd.posSemidef (gaussianIncrementJet_covariance u h)).trans
        (multivariateGaussian_zero_map_eq_centeredGaussianPDF hpd)
  have hset : X ⁻¹' (e ⁻¹' D) = gaussianSimultaneousSignChange u h := by
    ext ω
    change (∀ i, gaussianRegularProcess (u i) ω * (gaussianRegularProcess (u i) ω +
      h i * gaussianSecant (u i) (h i) ω) < 0) ↔
      ∀ i, gaussianRegularProcess (u i) ω * gaussianRegularProcess (u i+h i) ω < 0
    apply forall_congr'
    intro i
    unfold gaussianSecant
    rw [← mul_assoc, mul_inv_cancel₀ (hpos i).ne', one_mul, add_sub_cancel]
  have hP := Measure.map_apply_of_aemeasurable (gaussianIncrementJet_hasGaussianLaw u h).aemeasurable hpre
  change gaussianCoefficientMeasure.map X (e ⁻¹' D) = gaussianCoefficientMeasure (X ⁻¹' (e ⁻¹' D)) at hP
  rw [hLaw, hset, withDensity_apply _ hpre] at hP
  let g (p : (ι → ℝ) × (ι → ℝ)) := ENNReal.ofReal (centeredGaussianPDF C (Sum.elim p.1 p.2))
  have hg : Measurable g :=
    ((continuous_centeredGaussianPDF C).comp (by
      apply continuous_pi
      intro i
      cases i with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr i => exact (continuous_apply i).comp continuous_snd)).measurable.ennreal_ofReal
  have hpres : MeasurePreserving e.symm ((volume : Measure (ι → ℝ)).prod volume)
      (volume : Measure ((ι ⊕ ι) → ℝ)) :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have hIntegral : gaussianCoefficientMeasure (gaussianSimultaneousSignChange u h) =
      ∫⁻ p in D, g p ∂(volume.prod volume) := by
    rw [← hP, ← lintegral_indicator hpre, ← lintegral_indicator hD]
    rw [← hpres.map_eq, lintegral_map_equiv]
    apply lintegral_congr
    intro p
    have he : e.symm p ∈ e ⁻¹' D ↔ p ∈ D := by
      rw [mem_preimage, MeasurableEquiv.apply_symm_apply]
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp, indicator_of_mem (he.mpr hp)]
      rfl
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun hin => hp (he.mp hin))]
  rw [hIntegral]
  simpa only [D, g, gaussianSignChangeIntegral, signChangeBox, one_mul] using
    (lintegral_rescaled_sign_change_box h hpos hg).symm

theorem tendsto_gaussian_joint_signChange {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {u₀ : ι → ℝ} (hu₀ : Function.Injective u₀) {u h : α → ι → ℝ}
    (hu : Tendsto u l (𝓝 u₀)) (hh : Tendsto h l (𝓝 0))
    (hpos : ∀ᶠ t in l, ∀ i, 0 < h t i) :
    Tendsto (fun t => ENNReal.ofReal ((∏ i, h t i)⁻¹) *
        gaussianCoefficientMeasure (gaussianSimultaneousSignChange (u t) (h t))) l
      (𝓝 (∫⁻ y : ι → ℝ, ENNReal.ofReal
          (centeredGaussianPDF (gaussianPathJetCovariance u₀) (Sum.elim (fun _ => 0) y)) *
          (∏ i, ENNReal.ofReal |y i|))) := by
  have hC₀ := gaussianPathJetCovariance_posDef u₀ hu₀
  have hC := tendsto_gaussianIncrementJetCovariance hu hh (hpos.mono (fun _ ht i => (ht i).ne'))
  have hpsd (t : α) := gaussianIncrementJetCovariance_posSemidef (u t) (h t)
  have hlim := tendsto_gaussianSignChangeIntegral hC₀ hC (Eventually.of_forall hpsd) hh
  rw [← gaussianSignChangeIntegral_zero]
  apply hlim.congr'
  have hdet : ∀ᶠ t in l, 0 < (gaussianIncrementJetCovariance (u t) (h t)).det :=
    (tendsto_order.mp ((continuous_id.matrix_det.continuousAt.tendsto).comp hC)).1 _ hC₀.det_pos
  filter_upwards [hpos,hdet] with t ht hp
  exact (gaussianSimultaneousSignChange_scaled_eq (u t) (h t) ht
    ((hpsd t).posDef_iff_det_ne_zero.mpr hp.ne')).symm

noncomputable def gaussianSignChangeIntensity (u : ι → ℝ) : ℝ :=
  (gaussianSignChangeIntegral (gaussianPathJetCovariance u) 0).toReal

noncomputable def gaussianScaledSignProbability (u h : ι → ℝ) : ℝ :=
  (ENNReal.ofReal ((∏ i, h i)⁻¹) *
    gaussianCoefficientMeasure (gaussianSimultaneousSignChange u h)).toReal

theorem tendsto_gaussianScaledSignProbability {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {u₀ : ι → ℝ} (hu₀ : Function.Injective u₀) {u h : α → ι → ℝ}
    (hu : Tendsto u l (𝓝 u₀)) (hh : Tendsto h l (𝓝 0))
    (hpos : ∀ᶠ t in l, ∀ i, 0 < h t i) :
    Tendsto (fun t => gaussianScaledSignProbability (u t) (h t)) l
      (𝓝 (gaussianSignChangeIntensity u₀)) := by
  have hf := gaussianSignChangeIntegral_lt_top (gaussianPathJetCovariance_posDef u₀ hu₀) 0
  have ht := tendsto_gaussian_joint_signChange hu₀ hu hh hpos
  rw [← gaussianSignChangeIntegral_zero] at ht
  exact (ENNReal.continuousAt_toReal hf.ne).tendsto.comp ht

theorem continuousAt_gaussianSignChangeIntensity (u : ι → ℝ) (hu : Function.Injective u) :
    ContinuousAt gaussianSignChangeIntensity u := by
  have hC := gaussianPathJetCovariance_posDef u hu
  have hf := gaussianSignChangeIntegral_lt_top hC 0
  have ht := tendsto_gaussianSignChangeIntegral hC continuous_gaussianPathJetCovariance.continuousAt
    (Eventually.of_forall (fun v => Matrix.posSemidef_gram ℝ (fun i => gaussianJetL2 (Sum.map v v i))))
    (tendsto_const_nhds (x := (0 : ι → ℝ)))
  exact (ENNReal.continuousAt_toReal hf.ne).tendsto.comp ht

end KacLimitSet2611
