import Mathlib

/-! Density of a finite standard Gaussian vector and its image under a nonsingular matrix. -/

open MeasureTheory ProbabilityTheory Matrix Set WithLp
open scoped ENNReal BigOperators MatrixOrder

namespace KacLimitSet2611

theorem gaussianPi_eq_withDensity {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  have hms : MeasurableSet (univ.pi s) :=
    (measurableSet_pi countable_univ).mpr (Or.inl (fun i _ => hs i))
  rw [withDensity_apply _ hms, volume_pi, Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 1).integrableOn))
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg
      (fun i _ => gaussianPDFReal_nonneg _ _ _)))]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl
      (fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm)
  · exact fun i _ => integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)

private theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, e.measurableEmbedding.restrict_map, lintegral_map_equiv]
  simp only [MeasurableEquiv.symm_apply_apply]

theorem gaussianPi_map_matrix_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (toLin' A) =
      (volume : Measure (ι → ℝ)).withDensity (fun y =>
        ENNReal.ofReal (|(A.det)⁻¹| * ∏ i, gaussianPDFReal 0 1 (toLin' A⁻¹ y i))) := by
  let hInv : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  let e := (A.toLinearEquiv' hInv).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : (ι → ℝ) → (ι → ℝ)) = toLin' A := rfl
  have hes : (e.symm : (ι → ℝ) → (ι → ℝ)) = toLin' A⁻¹ := by
    have h := Matrix.toLinearEquiv'_symm_apply A hInv
    rw [invOf_eq_nonsing_inv] at h
    exact congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) => (f : (ι → ℝ) → (ι → ℝ))) h
  have hm : Measurable (fun y : ι → ℝ =>
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (e.symm y i))) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDFReal 0 1).comp
      ((measurable_pi_apply i).comp e.symm.measurable))
  rw [gaussianPi_eq_withDensity, ← he, map_withDensity_measurableEquiv, he,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hA, withDensity_smul_measure,
    ← withDensity_smul _ hm]
  congr 1
  funext y
  change ENNReal.ofReal |A.det⁻¹| *
    ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (e.symm y i)) = _
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← hes]

theorem multivariateGaussian_zero_map_ofLp_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hdet : C.det ≠ 0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map ofLp =
      (volume : Measure (ι → ℝ)).withDensity (fun y =>
        ENNReal.ofReal ((Real.sqrt C.det)⁻¹ *
          ∏ i, gaussianPDFReal 0 1 (toLin' (CFC.sqrt C)⁻¹ y i))) := by
  let A := CFC.sqrt C
  have hCdet : A.det ^ 2 = C.det := by
    rw [pow_two, ← det_mul]
    exact congrArg det (CFC.sqrt_mul_sqrt_self _ hC.nonneg)
  have hA : A.det ≠ 0 := by
    intro hz
    exact hdet (by simpa [hz] using hCdet.symm)
  have hdensity := gaussianPi_map_matrix_eq_withDensity hA
  have hc : |(A.det)⁻¹| = (Real.sqrt C.det)⁻¹ := by
    rw [← hCdet, Real.sqrt_sq_eq_abs, abs_inv]
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian]
  simp only [zero_add]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have he :
      ((ofLp (p := 2) ∘ (fun x => toEuclideanCLM (𝕜 := ℝ) A x)) ∘ toLp 2) =
        (toLin' A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := by
    funext x
    simp only [Function.comp_apply, ofLp_toEuclideanCLM, toLin'_apply]
  rw [he, hdensity, hc]

end KacLimitSet2611
