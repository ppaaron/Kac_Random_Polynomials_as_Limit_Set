import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem integrable_abs_rpow_gaussian_kernel {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2)) := by
  have hPos : IntegrableOn (fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2)) (Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_sq hb hs).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (show 0 < x from hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hPos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iio, neg_zero] using hPos

theorem integral_abs_rpow_gaussian_kernel {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    (∫ x : ℝ, |x| ^ s * Real.exp (-b * x ^ 2)) =
      b ^ (-(s + 1) / 2) * Real.Gamma ((s + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s) (b := b) (by norm_num) hs hb
  calc
    _ = ∫ x : ℝ, |x| ^ s * Real.exp (-b * |x| ^ 2) := by simp only [sq_abs]
    _ = 2 * ∫ x : ℝ in Ioi 0, x ^ s * Real.exp (-b * x ^ 2) :=
      integral_comp_abs (f := fun x : ℝ => x ^ s * Real.exp (-b * x ^ 2))
    _ = _ := by
      simp only [Real.rpow_two] at h
      rw [h]
      ring

theorem absolute_gaussian_kernel_moment_positive {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    0 < ∫ x : ℝ, |x| ^ s * Real.exp (-b * x ^ 2) := by
  rw [integral_abs_rpow_gaussian_kernel hb hs]
  exact mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by linarith only [hs]))

end KacFiniteMomentLimitSet
