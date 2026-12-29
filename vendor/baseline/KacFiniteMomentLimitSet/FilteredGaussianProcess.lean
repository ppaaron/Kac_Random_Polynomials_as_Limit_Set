import KacFiniteMomentLimitSet.GaussianWeightedJointLaw
import KacFiniteMomentLimitSet.FilteredVarianceGeometry
import KacFiniteMomentLimitSet.PolynomialGeometricSummability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Polynomial
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def filteredGaussianWeight (P : ℝ[X]) (u : ℝ) (n : ℕ) : ℝ :=
  P.eval (n : ℝ) * Real.tanh u ^ n / Real.sqrt (filteredGaussianVariance P u)

noncomputable def filteredGaussianProcessL2 (P : ℝ[X]) (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  gaussianWeightedSeriesL2 (filteredGaussianWeight P u)

theorem filteredGaussianWeight_absolute_summable (P : ℝ[X]) (u : ℝ) :
    Summable (fun n => |filteredGaussianWeight P u n|) :=
  summable_abs_polynomial_geometric_div P (Real.abs_tanh_lt_one u) _

theorem filteredGaussianProcessL2_measurable (P : ℝ[X]) (u : ℝ) :
    Measurable (filteredGaussianProcessL2 P u) := (Lp.stronglyMeasurable _).measurable

theorem filteredGaussianProcessL2_hasGaussianLaw (P : ℝ[X]) (u : ℝ) :
    HasGaussianLaw (filteredGaussianProcessL2 P u) gaussianCoefficientMeasure :=
  gaussianWeightedSeriesL2_hasGaussianLaw (filteredGaussianWeight_absolute_summable P u)

theorem filteredGaussianProcessL2_mean (P : ℝ[X]) (u : ℝ) :
    (∫ ω, filteredGaussianProcessL2 P u ω ∂gaussianCoefficientMeasure) = 0 :=
  gaussianWeightedSeriesL2_mean (filteredGaussianWeight_absolute_summable P u)

theorem filteredGaussianProcessL2_covariance (P Q : ℝ[X]) (u v : ℝ) :
    covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure =
      ∑' n, filteredGaussianWeight P u n * filteredGaussianWeight Q v n :=
  gaussianWeightedSeriesL2_covariance (filteredGaussianWeight_absolute_summable P u) (filteredGaussianWeight_absolute_summable Q v)

theorem filteredGaussianProcessL2_variance {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    variance (filteredGaussianProcessL2 P u) gaussianCoefficientMeasure = 1 := by
  have hV := filteredGaussianVariance_positive hP hu
  rw [filteredGaussianProcessL2, gaussianWeightedSeriesL2_variance (filteredGaussianWeight_absolute_summable P u)]
  have hTerm (n : ℕ) : filteredGaussianWeight P u n ^ 2 =
      P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n / filteredGaussianVariance P u := by
    unfold filteredGaussianWeight
    rw [div_pow, Real.sq_sqrt hV.le, mul_pow]
    have hPower : (Real.tanh u ^ n) ^ 2 = (Real.tanh u ^ 2) ^ n := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
    rw [hPower]
  simp_rw [hTerm]
  rw [tsum_div_const]
  exact div_self hV.ne'

theorem filteredGaussianProcessL2_standardLaw {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    HasLaw (filteredGaussianProcessL2 P u) (gaussianReal 0 1) gaussianCoefficientMeasure := by
  have hm : AEMeasurable (filteredGaussianProcessL2 P u) gaussianCoefficientMeasure :=
    (filteredGaussianProcessL2_measurable P u).aemeasurable
  refine ⟨hm, ?_⟩
  have h := (filteredGaussianProcessL2_hasGaussianLaw P u).isGaussian_map.eq_gaussianReal
    (gaussianCoefficientMeasure.map (filteredGaussianProcessL2 P u))
  rw [integral_map hm aestronglyMeasurable_id, variance_map aemeasurable_id hm] at h
  simpa only [id_eq, Function.id_comp, filteredGaussianProcessL2_mean,
    filteredGaussianProcessL2_variance hP hu, Real.toNNReal_one] using h

theorem filteredGaussianProcessL2_finiteJoint {ι : Type*} [Fintype ι] (P : ι → ℝ[X]) (u : ι → ℝ) :
    HasGaussianLaw (fun ω i => filteredGaussianProcessL2 (P i) (u i) ω) gaussianCoefficientMeasure :=
  gaussianWeightedSeriesL2_finiteJoint (fun i => filteredGaussianWeight (P i) (u i))
    (fun i => filteredGaussianWeight_absolute_summable (P i) (u i))

theorem filteredGaussianProcessL2_isGaussian (P : ℝ[X]) :
    IsGaussianProcess (fun u => filteredGaussianProcessL2 P u) gaussianCoefficientMeasure := by
  constructor
  intro I
  exact filteredGaussianProcessL2_finiteJoint (fun _ : I => P) (fun i => (i : ℝ))

theorem filteredGaussianProcessL2_ae_hasSum (P : ℝ[X]) (u : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, HasSum (fun n => filteredGaussianWeight P u n * ω n) (filteredGaussianProcessL2 P u ω) :=
  gaussianWeightedSeriesL2_ae_hasSum (filteredGaussianWeight_absolute_summable P u)

end KacFiniteMomentLimitSet
