import KacLimitSet2611.GaussianDerivL2
import KacLimitSet2611.GaussianL2Closure
import KacLimitSet2611.GaussianFiniteLinear

/-! Gaussian laws of every finite family of values and path derivatives,
including finite families that mix the two kinds of observation. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianJetFeature (t : ℝ ⊕ ℝ) (n : ℕ) : ℝ :=
  t.elim (sechFeature n) (sechFeatureDeriv n)

noncomputable def gaussianJetL2 (t : ℝ ⊕ ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  t.elim gaussianSechL2 gaussianSechDerivL2

noncomputable def gaussianJet (t : ℝ ⊕ ℝ) : (ℕ → ℝ) → ℝ :=
  t.elim gaussianRegularProcess gaussianRegularDeriv

theorem gaussianJetL2_eq_series (t : ℝ ⊕ ℝ) :
    gaussianJetL2 t = ∑' n, gaussianJetFeature t n • gaussianCoefficientL2 n := by
  cases t <;> rfl

theorem summable_norm_gaussianJetFeature (t : ℝ ⊕ ℝ) :
    Summable (fun n => ‖gaussianJetFeature t n‖) := by
  rcases t with u | u
  · simpa only [gaussianJetFeature, Sum.elim_inl, Real.norm_eq_abs] using summable_abs_sechFeature u
  · exact summable_norm_sechFeatureDeriv u

theorem tendsto_gaussianJetL2_partial (t : ℝ ⊕ ℝ) :
    Tendsto (fun N => ∑ n ∈ range N, gaussianJetFeature t n • gaussianCoefficientL2 n)
      atTop (𝓝 (gaussianJetL2 t)) := by
  rw [gaussianJetL2_eq_series]
  have hs : Summable (fun n => gaussianJetFeature t n • gaussianCoefficientL2 n) := by
    apply (summable_norm_gaussianJetFeature t).of_norm_bounded
    intro n
    rw [norm_smul, gaussianCoefficientL2_orthonormal.norm_eq_one, mul_one]
  exact hs.hasSum.tendsto_sum_nat

theorem gaussianJetL2_ae (t : ℝ ⊕ ℝ) :
    gaussianJetL2 t =ᵐ[gaussianCoefficientMeasure] gaussianJet t := by
  rcases t with u | u
  · exact gaussianSechL2_ae_regular u
  · exact gaussianSechDerivL2_ae_regular u

theorem measurable_gaussianJet (t : ℝ ⊕ ℝ) : Measurable (gaussianJet t) := by
  rcases t with u | u
  · exact measurable_gaussianRegularProcess u
  · exact measurable_gaussianRegularDeriv u

theorem gaussianJet_linearCombination {ι : Type*} [Fintype ι]
    (t : ι → ℝ ⊕ ℝ) (c : ι → ℝ) :
    HasGaussianLaw (fun ω => ∑ i, c i * gaussianJet (t i) ω) gaussianCoefficientMeasure := by
  classical
  let Y (N : ℕ) : Lp ℝ 2 gaussianCoefficientMeasure :=
    ∑ i, c i • ∑ n ∈ range N, gaussianJetFeature (t i) n • gaussianCoefficientL2 n
  have hg : ∀ N, HasGaussianLaw (Y N) gaussianCoefficientMeasure := by
    intro N
    have he : Y N = ∑ n ∈ range N,
        (∑ i, c i * gaussianJetFeature (t i) n) • gaussianCoefficientL2 n := by
      dsimp [Y]
      simp_rw [smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [he]
    exact gaussianL2_range_sum gaussianCoefficientL2 gaussianCoefficientL2_gaussian
      gaussianCoefficientL2_independent (fun n => ∑ i, c i * gaussianJetFeature (t i) n) N
  have hl : Tendsto Y atTop (𝓝 (∑ i, c i • gaussianJetL2 (t i))) :=
    tendsto_finset_sum univ (fun i _ => (tendsto_gaussianJetL2_partial (t i)).const_smul (c i))
  apply (gaussianL2_limit hg hl).congr
  filter_upwards [
    l2_weighted_finset_sum_ae univ c (fun i => gaussianJetL2 (t i)),
    (Finset.eventually_all univ).mpr (fun i _ => gaussianJetL2_ae (t i))] with ω hs he
  rw [hs]
  exact Finset.sum_congr rfl (fun i hi => by rw [he i hi])

theorem gaussianJet_finiteJoint {ι : Type*} [Fintype ι] (t : ι → ℝ ⊕ ℝ) :
    HasGaussianLaw (fun ω i => gaussianJet (t i) ω) gaussianCoefficientMeasure :=
  gaussian_pi_of_linearCombinations (fun i => gaussianJet (t i))
    (fun i => (measurable_gaussianJet (t i)).aemeasurable) (gaussianJet_linearCombination t)

theorem gaussianJet_isGaussian : IsGaussianProcess gaussianJet gaussianCoefficientMeasure := by
  constructor
  intro I
  exact gaussianJet_finiteJoint (fun i : I => i.val)

theorem gaussianRegularProcess_value_derivative_joint (u v : ℝ) :
    HasGaussianLaw (fun ω => (gaussianRegularProcess u ω, gaussianRegularDeriv v ω))
      gaussianCoefficientMeasure := by
  let t : Bool → ℝ ⊕ ℝ
    | false => Sum.inl u
    | true => Sum.inr v
  let A : (Bool → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) false).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true)
  exact (gaussianJet_finiteJoint t).map_of_measurable A A.continuous.measurable

end KacLimitSet2611
