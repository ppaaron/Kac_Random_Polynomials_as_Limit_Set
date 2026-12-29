import KacSecondMomentLimitSet.FreshFieldPastDifference
import KacSecondMomentLimitSet.RobustProfileUnderApproximation

set_option autoImplicit false

open Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem translated_interval_zero_set_ncard (f : ℝ → ℝ) (a L b : ℝ) :
    {u | u ∈ Icc a (a+L) ∧ f (u+b) = 0}.ncard =
      {u | u ∈ Icc (a+b) (a+b+L) ∧ f u = 0}.ncard := by
  have hImage : (fun u : ℝ => u+b) '' {u | u ∈ Icc a (a+L) ∧ f (u+b) = 0} =
      {u | u ∈ Icc (a+b) (a+b+L) ∧ f u = 0} := by
    ext u
    constructor
    · rintro ⟨v,⟨hv,hZero⟩,rfl⟩
      exact ⟨⟨by linarith only [hv.1],by linarith only [hv.2]⟩,hZero⟩
    · rintro ⟨hu,hZero⟩
      refine ⟨u-b,⟨⟨by linarith only [hu.1],by linarith only [hu.2]⟩,?_⟩,by ring⟩
      simpa only [sub_add_cancel] using hZero
  rw [←hImage,Set.ncard_image_of_injective _ (fun u v h => add_right_cancel h)]

theorem translated_section_root_count {ξ : ℕ → ℝ} {n : ℕ}
    (hP : kacPolynomial ξ n ≠ 0) (a L b : ℝ) :
    {u | u ∈ Icc a (a+L) ∧ (complexNormalizedSection ξ n ((u : ℂ)+(b : ℂ))).re = 0}.ncard =
      realRootCount (kacPolynomial ξ n) (Icc (Real.tanh (a+b)) (Real.tanh (a+b+L))) := by
  simp only [←Complex.ofReal_add,complexNormalizedSection_ofReal,Complex.ofReal_re]
  rw [translated_interval_zero_set_ncard,ncard_kacSechEval_interval_eq_realRootCount hP]

end KacSecondMomentLimitSet
