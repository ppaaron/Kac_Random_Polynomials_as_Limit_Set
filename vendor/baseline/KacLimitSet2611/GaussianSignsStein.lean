import KacLimitSet2611.GaussianShiftedSignDifference
import KacLimitSet2611.FinProductDifference

/-! Gaussian integration by parts for a product of real signs. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

private noncomputable def shiftedSignDifferenceTerm {n : ℕ} (v c : Fin n → ℝ)
    (s : ℝ) (i : Fin n) : (ℕ → ℝ) → ℝ :=
  shiftedGaussianSignDifference (v i) (fun j : {j : Fin n // j ≠ i} => v j.val)
    (s*c i) (fun j => s*(if j.val < i then c j.val else 0))

theorem shiftedGaussianSignMoment_sub_eq_sum {n : ℕ} (v c : Fin n → ℝ) (s : ℝ) :
    shiftedGaussianSignMoment v (fun i => s*c i) - shiftedGaussianSignMoment v 0 =
      ∑ i : Fin n, ∫ ω,
        shiftedGaussianSignDifference (v i) (fun j : {j : Fin n // j ≠ i} => v j.val)
          (s*c i) (fun j => s*(if j.val < i then c j.val else 0)) ω ∂gaussianCoefficientMeasure := by
  have h (ω : ℕ → ℝ) : shiftedGaussianSignProduct v (fun i => s*c i) ω -
      shiftedGaussianSignProduct v 0 ω = ∑ i, shiftedSignDifferenceTerm v c s i ω := by
    let f (i : Fin n) := Real.sign (gaussianRegularProcess (v i) ω+s*c i)
    let g (i : Fin n) := Real.sign (gaussianRegularProcess (v i) ω)
    have hs : shiftedGaussianSignProduct v 0 ω = ∏ i, g i := by
      simp only [shiftedGaussianSignProduct, g, Pi.zero_apply, add_zero]
    rw [hs]
    change (∏ i, f i) - (∏ i, g i) = _
    rw [prod_fin_sub_prod_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [prod_fin_skip_eq_subtype]
    unfold shiftedSignDifferenceTerm shiftedGaussianSignDifference shiftedGaussianSignProduct
    apply congrArg (fun x : ℝ => (f i-g i)*x)
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < i <;> simp only [f, g, hj, if_true, if_false, mul_zero, add_zero]
  have hi (i : Fin n) : Integrable (shiftedSignDifferenceTerm v c s i) gaussianCoefficientMeasure :=
    integrable_shiftedGaussianSignDifference _ _ _ _
  simp only [shiftedGaussianSignMoment]
  rw [← integral_sub (integrable_shiftedGaussianSignProduct _ _) (integrable_shiftedGaussianSignProduct _ _)]
  simp only [h]
  exact integral_finset_sum _ (fun i _ => hi i)

theorem hasDerivAt_shiftedGaussianSignMoment {n : ℕ} (v c : Fin n → ℝ) (hv : Function.Injective v) :
    HasDerivAt (fun s => shiftedGaussianSignMoment v (fun i => s*c i))
      (∑ i : Fin n, (2*c i) * ∫ ω, gaussianPDFReal 0 1 0 *
        ∏ j : {j : Fin n // j ≠ i},
          Real.sign (Real.sinh (v j.val - v i)*gaussianRegularProcess (v j.val) ω)
        ∂gaussianCoefficientMeasure) 0 := by
  have h (i : Fin n) := tendsto_integral_shiftedGaussianSignDifference (v i)
    (fun j : {j : Fin n // j ≠ i} => v j.val)
    (fun j => if j.val < i then c j.val else 0)
    (fun j he => j.property (hv he)) (c i)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (tendsto_finset_sum Finset.univ (fun i _ => h i)).congr'
  filter_upwards with s
  simp only [zero_add, zero_mul, ← Pi.zero_def, smul_eq_mul]
  rw [shiftedGaussianSignMoment_sub_eq_sum, Finset.mul_sum]

theorem integral_gaussianRegularProcess_mul_signProduct_eq_sum {n : ℕ} (a : ℝ)
    (v : Fin n → ℝ) (hv : Function.Injective v) :
    (∫ ω, gaussianRegularProcess a ω * ∏ i, Real.sign (gaussianRegularProcess (v i) ω)
        ∂gaussianCoefficientMeasure) =
      ∑ i : Fin n, (2*sechCovariance (v i) a) *
        ∫ ω, gaussianPDFReal 0 1 0 *
          ∏ j : {j : Fin n // j ≠ i},
            Real.sign (Real.sinh (v j.val - v i)*gaussianRegularProcess (v j.val) ω)
          ∂gaussianCoefficientMeasure := by
  simpa only [shiftedGaussianSignProduct, Pi.zero_apply, add_zero] using
    (hasDerivAt_shiftedGaussianSignMoment_covariance a v).deriv.symm.trans
      (hasDerivAt_shiftedGaussianSignMoment v (fun i => sechCovariance (v i) a) hv).deriv

end KacLimitSet2611
