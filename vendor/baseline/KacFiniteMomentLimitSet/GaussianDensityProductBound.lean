import KacLimitSet2611.CenteredGaussianDensity

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Matrix Finset

namespace KacFiniteMomentLimitSet

theorem centeredGaussianPDF_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ centeredGaussianPDF C x := by
  unfold centeredGaussianPDF
  positivity

theorem gaussian_density_product_integral_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {d B : ℝ} (hd : 0 < d) (hdet : d ≤ C.det)
    (hB : 0 < B) (hTrace : C.trace ≤ B) (g : ι → ℝ → ℝ)
    (hg : ∀ i, Measurable (g i)) (hg₀ : ∀ i x, 0 ≤ g i x)
    (hInt : ∀ i, Integrable (fun x : ℝ => g i x * Real.exp (-(x ^ 2) / (2 * B)))) :
    Integrable (fun x : ι → ℝ => ∏ i, g i (x i))
      ((volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x))) ∧
    (∫ x : ι → ℝ, ∏ i, g i (x i)
      ∂(volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x))) ≤
      ((Real.sqrt d)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι) *
        ∏ i, ∫ x : ℝ, g i x * Real.exp (-(x ^ 2) / (2 * B)) := by
  let K : ℝ := (Real.sqrt d)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι
  let w : ι → ℝ → ℝ := fun i x => g i x * Real.exp (-(x ^ 2) / (2 * B))
  have hProd (x : ι → ℝ) :
      (∏ i, g i (x i)) * Real.exp (-(∑ i, x i ^ 2) / (2 * B)) = ∏ i, w i (x i) := by
    dsimp only [w]
    rw [prod_mul_distrib, ← Real.exp_sum, ← sum_div, sum_neg_distrib]
  have hPoint (x : ι → ℝ) :
      centeredGaussianPDF C x * (∏ i, g i (x i)) ≤ K * ∏ i, w i (x i) := by
    calc
      _ ≤ (K * Real.exp (-(∑ i, x i ^ 2) / (2 * B))) * (∏ i, g i (x i)) :=
        mul_le_mul_of_nonneg_right (centeredGaussianPDF_le_of_det_trace hC hd hdet hB hTrace x)
          (prod_nonneg (fun i _ => hg₀ i _))
      _ = _ := by rw [← hProd]; ring
  have hEnvelope : Integrable (fun x : ι → ℝ => K * ∏ i, w i (x i)) :=
    (Integrable.fintype_prod hInt).const_mul K
  have hProdMeas : Measurable (fun x : ι → ℝ => ∏ i, g i (x i)) :=
    Finset.measurable_prod _ (fun i _ => (hg i).comp (measurable_pi_apply i))
  have hWeighted : Integrable (fun x : ι → ℝ => centeredGaussianPDF C x * ∏ i, g i (x i)) := by
    apply hEnvelope.mono' ((continuous_centeredGaussianPDF C).measurable.mul hProdMeas).aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (centeredGaussianPDF_nonnegative C x)
        (prod_nonneg (fun i _ => hg₀ i _)))]
      exact hPoint x)
  have hBound := integral_mono hWeighted hEnvelope hPoint
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod] at hBound
  have hDensity : Measurable (fun x : ι → ℝ => ENNReal.ofReal (centeredGaussianPDF C x)) :=
    (continuous_centeredGaussianPDF C).measurable.ennreal_ofReal
  have hFinite : ∀ᵐ x : ι → ℝ ∂(volume : Measure (ι → ℝ)), ENNReal.ofReal (centeredGaussianPDF C x) < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  refine ⟨?_, ?_⟩
  · apply (integrable_withDensity_iff_integrable_smul₀' hDensity.aemeasurable hFinite).mpr
    simpa only [ENNReal.toReal_ofReal (centeredGaussianPDF_nonnegative C _), smul_eq_mul] using hWeighted
  · rw [integral_withDensity_eq_integral_toReal_smul hDensity hFinite]
    simpa only [ENNReal.toReal_ofReal (centeredGaussianPDF_nonnegative C _), smul_eq_mul] using hBound

end KacFiniteMomentLimitSet
