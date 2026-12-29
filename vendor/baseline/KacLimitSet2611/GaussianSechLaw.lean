import KacLimitSet2611.GaussianSechL2
import KacLimitSet2611.GaussianFiniteLinear
import KacLimitSet2611.GaussianL2Closure

/-! Gaussianity of the actual infinite coefficient series, including every finite
joint law. The construction remains on the original coefficient product space. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace KacLimitSet2611

theorem gaussianSechPartialL2_gaussian (N : ℕ) (u : ℝ) :
    HasGaussianLaw (gaussianSechPartialL2 N u) gaussianCoefficientMeasure :=
  gaussianL2_range_sum gaussianCoefficientL2 gaussianCoefficientL2_gaussian
    gaussianCoefficientL2_independent (fun n => sechFeature n u) N

theorem gaussianSechProcess_gaussian (u : ℝ) :
    HasGaussianLaw (gaussianSechProcess u) gaussianCoefficientMeasure :=
  gaussianL2_limit (fun N => gaussianSechPartialL2_gaussian N u)
    (tendsto_gaussianSechPartialL2 u)

theorem gaussianSechProcess_linearCombination {ι : Type*} [Fintype ι]
    (u c : ι → ℝ) : HasGaussianLaw (fun ω => ∑ i, c i * gaussianSechProcess (u i) ω)
      gaussianCoefficientMeasure := by
  let Y (N : ℕ) : Lp ℝ 2 gaussianCoefficientMeasure :=
    ∑ i, c i • gaussianSechPartialL2 N (u i)
  have hg : ∀ N, HasGaussianLaw (Y N) gaussianCoefficientMeasure := by
    intro N
    have he : Y N = ∑ n ∈ range N, (∑ i, c i * sechFeature n (u i)) • gaussianCoefficientL2 n := by
      dsimp [Y, gaussianSechPartialL2, sechHilbertPartial]
      simp_rw [smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [he]
    exact gaussianL2_range_sum gaussianCoefficientL2 gaussianCoefficientL2_gaussian
      gaussianCoefficientL2_independent (fun n => ∑ i, c i * sechFeature n (u i)) N
  have hl : Tendsto Y atTop (𝓝 (∑ i, c i • gaussianSechL2 (u i))) :=
    tendsto_finset_sum univ (fun i _ => (tendsto_gaussianSechPartialL2 (u i)).const_smul (c i))
  exact (gaussianL2_limit hg hl).congr
    (l2_weighted_finset_sum_ae univ c (fun i => gaussianSechL2 (u i)))

theorem gaussianSechProcess_finiteJoint {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    HasGaussianLaw (fun ω i => gaussianSechProcess (u i) ω) gaussianCoefficientMeasure :=
  gaussian_pi_of_linearCombinations (fun i => gaussianSechProcess (u i))
    (fun i => (measurable_gaussianSechProcess (u i)).aemeasurable)
    (fun c => gaussianSechProcess_linearCombination u c)

theorem gaussianSechProcess_isGaussian :
    IsGaussianProcess gaussianSechProcess gaussianCoefficientMeasure := by
  constructor
  intro I
  exact gaussianSechProcess_finiteJoint (fun i : I => (i : ℝ))

theorem gaussianSechProcess_standardLaw (u : ℝ) :
    HasLaw (gaussianSechProcess u) (gaussianReal 0 1) gaussianCoefficientMeasure := by
  refine ⟨(measurable_gaussianSechProcess u).aemeasurable, ?_⟩
  have h := (gaussianSechProcess_gaussian u).isGaussian_map.eq_gaussianReal
    (gaussianCoefficientMeasure.map (gaussianSechProcess u))
  rw [integral_map (measurable_gaussianSechProcess u).aemeasurable aestronglyMeasurable_id,
    variance_map aemeasurable_id (measurable_gaussianSechProcess u).aemeasurable] at h
  simpa only [id_eq, Function.id_comp, gaussianSechProcess_mean, gaussianSechProcess_variance,
    Real.toNNReal_one] using h

end KacLimitSet2611
