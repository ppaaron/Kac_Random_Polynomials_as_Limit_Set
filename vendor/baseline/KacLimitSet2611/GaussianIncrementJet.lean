import KacLimitSet2611.GaussianSecantL2
import KacLimitSet2611.GaussianJetNondegenerate
import KacLimitSet2611.GaussianSechContinuity

/-! Actual finite Gaussian vectors of values and secants, and their nondegenerate limiting law. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

variable {ι : Type*}

noncomputable def gaussianIncrementJet (u h : ι → ℝ) : (ι ⊕ ι) → (ℕ → ℝ) → ℝ :=
  Sum.elim (fun i => gaussianRegularProcess (u i)) (fun i => gaussianSecant (u i) (h i))

noncomputable def gaussianIncrementJetL2 (u h : ι → ℝ) :
    (ι ⊕ ι) → Lp ℝ 2 gaussianCoefficientMeasure :=
  Sum.elim (fun i => gaussianSechL2 (u i)) (fun i => gaussianSecantL2 (u i) (h i))

noncomputable def gaussianIncrementJetCovariance (u h : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.gram ℝ (gaussianIncrementJetL2 u h)

noncomputable def gaussianPathJetCovariance (u : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.gram ℝ (fun i => gaussianJetL2 (Sum.map u u i))

theorem gaussianIncrementJetL2_ae (u h : ι → ℝ) (i : ι ⊕ ι) :
    gaussianIncrementJetL2 u h i =ᵐ[gaussianCoefficientMeasure] gaussianIncrementJet u h i := by
  cases i with
  | inl i => exact gaussianSechL2_ae_regular _
  | inr i => exact gaussianSecantL2_ae _ _

theorem gaussianIncrementJet_mean (u h : ι → ℝ) (i : ι ⊕ ι) :
    (∫ ω, gaussianIncrementJet u h i ω ∂gaussianCoefficientMeasure) = 0 := by
  cases i with
  | inl i =>
    exact (integral_congr_ae (gaussianSechL2_ae_regular _)).symm.trans (gaussianSechProcess_mean _)
  | inr i => exact gaussianSecant_mean _ _

theorem gaussianIncrementJet_covariance (u h : ι → ℝ) (i j : ι ⊕ ι) :
    covariance (gaussianIncrementJet u h i) (gaussianIncrementJet u h j) gaussianCoefficientMeasure =
      gaussianIncrementJetCovariance u h i j := by
  rw [← covariance_congr_ae_real (gaussianIncrementJetL2_ae u h i) (gaussianIncrementJetL2_ae u h j),
    l2_covariance_eq, integral_congr_ae (gaussianIncrementJetL2_ae u h i),
    gaussianIncrementJet_mean, zero_mul, sub_zero]
  rfl

theorem gaussianIncrementJet_hasGaussianLaw [Fintype ι] (u h : ι → ℝ) :
    HasGaussianLaw (fun ω i => gaussianIncrementJet u h i ω) gaussianCoefficientMeasure := by
  let t : (ι ⊕ ι) → ℝ ⊕ ℝ := Sum.elim (fun i => Sum.inl (u i)) (fun i => Sum.inl (u i+h i))
  let proj (i : ι ⊕ ι) : ((ι ⊕ ι) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : ((ι ⊕ ι) → ℝ) →L[ℝ] ((ι ⊕ ι) → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim
      (fun i : ι => proj (Sum.inl i))
      (fun i : ι => (h i)⁻¹ • (proj (Sum.inr i) - proj (Sum.inl i))))
  convert (gaussianJet_finiteJoint t).map L using 1
  funext ω i
  cases i <;> rfl

theorem gaussianIncrementJetCovariance_posSemidef [Fintype ι] (u h : ι → ℝ) :
    (gaussianIncrementJetCovariance u h).PosSemidef :=
  Matrix.posSemidef_gram ℝ _

theorem gaussianPathJetCovariance_posDef [Fintype ι] (u : ι → ℝ) (hu : Function.Injective u) :
    (gaussianPathJetCovariance u).PosDef := by
  unfold gaussianPathJetCovariance
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_gram ℝ _)
  intro c hc
  have hnonzero : ∃ i : ι, c (Sum.inl i) ≠ 0 ∨ c (Sum.inr i) ≠ 0 := by
    by_contra! h
    apply hc
    funext i
    cases i with
    | inl i => exact (h i).1
    | inr i => exact (h i).2
  rw [Matrix.star_dotProduct_gram_mulVec, real_inner_self_eq_norm_sq, Fintype.sum_sum_type]
  change 0 < ‖gaussianJetCombinationL2 u (fun i => c (Sum.inl i)) (fun i => c (Sum.inr i))‖^2
  rw [← gaussianJetCombination_variance_eq_norm_sq]
  exact gaussianRegularJet_variance_pos u _ _ hu hnonzero

theorem continuous_gaussianPathJetCovariance : Continuous (gaussianPathJetCovariance (ι := ι)) := by
  have hc (i : ι ⊕ ι) : Continuous (fun u : ι → ℝ => gaussianJetL2 (Sum.map u u i)) := by
    cases i with
    | inl i => exact continuous_gaussianSechL2.comp (continuous_apply i)
    | inr i => exact continuous_gaussianSechDerivL2.comp (continuous_apply i)
  exact continuous_matrix (fun i j => (hc i).inner (hc j))

theorem tendsto_gaussianIncrementJetCovariance {α : Type*} {l : Filter α}
    {u₀ : ι → ℝ} {u h : α → ι → ℝ} (hu : Tendsto u l (𝓝 u₀))
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ t in l, ∀ i, h t i ≠ 0) :
    Tendsto (fun t => gaussianIncrementJetCovariance (u t) (h t)) l
      (𝓝 (gaussianPathJetCovariance u₀)) := by
  have hs (i : ι ⊕ ι) :
      Tendsto (fun t => gaussianIncrementJetL2 (u t) (h t) i) l
        (𝓝 (gaussianJetL2 (Sum.map u₀ u₀ i))) := by
    cases i with
    | inl i =>
      exact continuous_gaussianSechL2.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hu) i)
    | inr i =>
      exact tendsto_gaussianSecantL2 ((tendsto_pi_nhds.mp hu) i) ((tendsto_pi_nhds.mp hh) i)
        (hne.mono (fun _ ht => ht i))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (hs i).inner (hs j)

end KacLimitSet2611
