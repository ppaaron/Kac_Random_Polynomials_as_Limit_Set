import KacLimitSet2611.GaussianCoefficientSpace
import KacLimitSet2611.L2RandomMoments

/-! The given Gaussian coordinates embedded in L2, with proved orthonormality. -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace KacLimitSet2611

noncomputable def gaussianCoefficientL2 (n : ℕ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  (gaussianCoefficient_memLp n).toLp (gaussianCoefficient n)

theorem gaussianCoefficientL2_ae (n : ℕ) :
    gaussianCoefficientL2 n =ᵐ[gaussianCoefficientMeasure] gaussianCoefficient n :=
  (gaussianCoefficient_memLp n).coeFn_toLp

theorem gaussianCoefficientL2_mean (n : ℕ) :
    (∫ ω, gaussianCoefficientL2 n ω ∂gaussianCoefficientMeasure) = 0 :=
  (integral_congr_ae (gaussianCoefficientL2_ae n)).trans (gaussianCoefficient_mean n)

theorem gaussianCoefficientL2_inner (i j : ℕ) :
    ⟪gaussianCoefficientL2 i, gaussianCoefficientL2 j⟫ = if i=j then 1 else 0 := by
  rw [l2_inner_eq_integral_mul]
  have he : (∫ ω, gaussianCoefficientL2 i ω * gaussianCoefficientL2 j ω
      ∂gaussianCoefficientMeasure) =
      ∫ ω, gaussianCoefficient i ω * gaussianCoefficient j ω ∂gaussianCoefficientMeasure := by
    apply integral_congr_ae
    filter_upwards [gaussianCoefficientL2_ae i, gaussianCoefficientL2_ae j] with ω hi hj
    rw [hi,hj]
  rw [he]
  split_ifs with h
  · subst j
    simpa only [pow_two] using gaussianCoefficient_second_moment i
  · rw [(gaussianCoefficient_independent.indepFun h).integral_fun_mul_eq_mul_integral
      (gaussianCoefficient_memLp i).aestronglyMeasurable
      (gaussianCoefficient_memLp j).aestronglyMeasurable,
      gaussianCoefficient_mean, gaussianCoefficient_mean, mul_zero]

theorem gaussianCoefficientL2_orthonormal : Orthonormal ℝ gaussianCoefficientL2 :=
  orthonormal_iff_ite.mpr gaussianCoefficientL2_inner

theorem gaussianCoefficientL2_gaussian (n : ℕ) :
    HasGaussianLaw (gaussianCoefficientL2 n) gaussianCoefficientMeasure :=
  (gaussianCoefficient_gaussian n).congr (gaussianCoefficientL2_ae n).symm

theorem gaussianCoefficientL2_independent :
    iIndepFun (fun n => (gaussianCoefficientL2 n : (ℕ → ℝ) → ℝ)) gaussianCoefficientMeasure :=
  gaussianCoefficient_independent.congr (fun n => (gaussianCoefficientL2_ae n).symm)

end KacLimitSet2611
