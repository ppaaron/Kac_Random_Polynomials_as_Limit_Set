import KacChapterSeven.AvailableMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def pairMix : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((√2)⁻¹ : ℝ) • ((X+Y).prod (X-Y))

theorem pairMix_eval (z : ℝ × ℝ) :
    pairMix z = ((z.1+z.2)/√2,(z.1-z.2)/√2) := by
  simp only [pairMix,ContinuousLinearMap.smul_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,Prod.smul_mk,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem gaussian_dual (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1:ℝ):ℂ)^2/2) := by
  have h : charFunDual (gaussianReal 0 1) L = charFun (gaussianReal 0 1) (L 1) := by
    rw [charFunDual_apply,charFun_apply_real]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have he : L x = L 1 * x := by
      simpa [smul_eq_mul,mul_comm] using L.map_smul x (1:ℝ)
    dsimp only
    rw [he,Complex.ofReal_mul]
  rw [h,charFun_gaussianReal]
  simp [neg_div]

theorem dual_mix_norm (L : StrongDual ℝ (ℝ × ℝ)) :
    L (pairMix (1,0)) ^ 2 + L (pairMix (0,1)) ^ 2 = L (1,0)^2 + L (0,1)^2 := by
  have he : pairMix (1,0) = ((√2)⁻¹ : ℝ) • ((1,0)+(0,1) : ℝ × ℝ) := by
    rw [pairMix_eval]
    simp
  have hf : pairMix (0,1) = ((√2)⁻¹ : ℝ) • ((1,0)-(0,1) : ℝ × ℝ) := by
    rw [pairMix_eval]
    simp [neg_div]
  rw [he,hf,map_smul,map_smul,map_add,map_sub,smul_eq_mul,smul_eq_mul,
    mul_pow,mul_pow,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem pairMix_law :
    MeasurePreserving pairMix ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine ⟨pairMix.measurable,Measure.ext_of_charFunDual ?_⟩
  funext L
  rw [charFunDual_map,charFunDual_prod,charFunDual_prod]
  simp only [gaussian_dual,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply,←Complex.exp_add]
  congr 1
  have h := congrArg Complex.ofReal (dual_mix_norm L)
  push_cast at h
  linear_combination -1/2 * h

end KacChapterSeven
