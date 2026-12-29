import KacFiniteMomentLimitSet.GaussianDensityProductBound
import KacFiniteMomentLimitSet.AbsoluteGaussianKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Matrix Finset

namespace KacFiniteMomentLimitSet

theorem gaussian_absolute_product_power_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {d B s : ℝ} (hd : 0 < d) (hdet : d ≤ C.det)
    (hB : 0 < B) (hTrace : C.trace ≤ B) (hs : -1 < s) :
    Integrable (fun x : ι → ℝ => ∏ i, |x i| ^ s)
      ((volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x))) ∧
    (∫ x : ι → ℝ, ∏ i, |x i| ^ s
      ∂(volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x))) ≤
      ((Real.sqrt d)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι) *
        ((1 / (2 * B)) ^ (-(s + 1) / 2) * Real.Gamma ((s + 1) / 2)) ^ Fintype.card ι := by
  have hRate : 0 < 1 / (2 * B) := by positivity
  have hKernel :
      (fun x : ℝ => |x| ^ s * Real.exp (-(1 / (2 * B)) * x ^ 2)) =
      (fun x : ℝ => |x| ^ s * Real.exp (-(x ^ 2) / (2 * B))) := by
    funext x
    exact congrArg (fun t : ℝ => |x| ^ s * Real.exp t) (by ring)
  have hOne : Integrable (fun x : ℝ => |x| ^ s * Real.exp (-(x ^ 2) / (2 * B))) := by
    rw [← hKernel]
    exact integrable_abs_rpow_gaussian_kernel hRate hs
  have h := gaussian_density_product_integral_bound hC hd hdet hB hTrace
    (fun (_i : ι) x => |x| ^ s)
    (fun _ => measurable_abs.pow measurable_const)
    (fun _ x => Real.rpow_nonneg (abs_nonneg x) s) (fun _ => hOne)
  refine ⟨h.1, ?_⟩
  have hOneValue :
      (∫ x : ℝ, |x| ^ s * Real.exp (-(x ^ 2) / (2 * B))) =
      (1 / (2 * B)) ^ (-(s + 1) / 2) * Real.Gamma ((s + 1) / 2) := by
    rw [← hKernel]
    exact integral_abs_rpow_gaussian_kernel hRate hs
  simpa only [hOneValue, prod_const, card_univ] using h.2

end KacFiniteMomentLimitSet
