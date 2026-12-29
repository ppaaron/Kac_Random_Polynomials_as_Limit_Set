import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic

/-! A quadratic exponential tail for the scalar Gaussian law. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem standardGaussian_real_abs_gt_le {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 1).real {x | R < |x|} ≤ 2*Real.exp (-R^2/2) := by
  let μ := gaussianReal 0 1
  have hi (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*id x)) μ :=
    integrable_exp_mul_gaussianReal t
  have hp := measure_ge_le_exp_mul_mgf (X:=id) (μ:=μ) R hR (hi R)
  have hm := measure_le_le_exp_mul_mgf (X:=id) (μ:=μ) (-R) (neg_nonpos.mpr hR) (hi (-R))
  have hp' : μ.real (Ici R) ≤ Real.exp (-R^2/2) := by
    convert hp using 1
    rw [mgf_id_gaussianReal,← Real.exp_add]
    congr 1
    norm_num
    ring
  have hm' : μ.real (Iic (-R)) ≤ Real.exp (-R^2/2) := by
    convert hm using 1
    rw [mgf_id_gaussianReal,← Real.exp_add]
    congr 1
    norm_num
    ring
  have hsub : {x : ℝ | R < |x|} ⊆ Ici R ∪ Iic (-R) := by
    intro x hx
    change R < |x| at hx
    rcases (lt_abs.mp hx) with h | h
    · exact Or.inl h.le
    · exact Or.inr (show x ≤ -R by linarith only [h])
  calc
    _ ≤ μ.real (Ici R ∪ Iic (-R)) := measureReal_mono hsub
    _ ≤ μ.real (Ici R) + μ.real (Iic (-R)) := measureReal_union_le _ _
    _ ≤ _ := by linarith only [hp',hm']

end KacLimitSet2611

