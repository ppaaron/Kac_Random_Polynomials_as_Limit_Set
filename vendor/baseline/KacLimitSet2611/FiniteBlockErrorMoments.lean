import KacLimitSet2611.FiniteBlockLocalMGFCoupling
import KacLimitSet2611.ExactFiniteQuantileBlocks
import KacLimitSet2611.NormalizedConvolutionUnitMoments
import KacLimitSet2611.StandardizedConvolutionCDFRate

/-! The unnormalized total error of a coupled block is centered,
square integrable, and has variance given by the normalized error. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem finiteBlockTotalError_moments
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} (hd : 0 < d)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1)
    {P : Measure ((Fin d → ℝ) × (Fin d → ℝ))} [IsProbabilityMeasure P]
    (hP₁ : P.map Prod.fst = infinitePi (fun _ : Fin d => ν))
    (hP₂ : P.map Prod.snd = standardGaussianFinProduct d) :
    MemLp finiteBlockTotalError 2 P ∧ (∫ p,finiteBlockTotalError p ∂P)=0 ∧
      (∫ p,(finiteBlockTotalError p)^2 ∂P) =
      (d:ℝ)*(∫ p,(normalizedFiniteBlockSum p.1-normalizedFiniteBlockSum p.2)^2 ∂P) := by
  let A := Fin d → ℝ
  let T : A → ℝ := normalizedFiniteBlockSum
  let X (p : A × A) := T p.1
  let Y (p : A × A) := T p.2
  let G := gaussianReal 0 1
  have hT := measurable_normalizedFiniteBlockSum d
  have hX : Measurable X := hT.comp measurable_fst
  have hY : Measurable Y := hT.comp measurable_snd
  have hXlaw : HasLaw X (normalizedConvolutionLaw ν d) P := by
    refine ⟨hX.aemeasurable,?_⟩
    change P.map (T ∘ Prod.fst) = _
    rw [← Measure.map_map hT measurable_fst,hP₁,map_normalizedFiniteBlockSum]
  have hYlaw : HasLaw Y G P := by
    refine ⟨hY.aemeasurable,?_⟩
    change P.map (T ∘ Prod.snd) = _
    rw [← Measure.map_map hT measurable_snd,hP₂]
    have h : standardGaussianFinProduct d = infinitePi (fun _ : Fin d => G) := rfl
    rw [h,map_normalizedFiniteBlockSum,show G=gaussianReal 0 1 from rfl,
      normalizedConvolutionLaw_standardGaussian hd]
  obtain ⟨_,hn₁,hn₂⟩ := normalizedConvolutionLaw_unit_moments hmean hsq hd
  have hX₁ : (∫ p,X p ∂P)=0 := (hXlaw.integral_comp measurable_id.aestronglyMeasurable).trans hn₁
  have hY₁ : (∫ p,Y p ∂P)=0 :=
    (hYlaw.integral_comp measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  have hX₂ : (∫ p,(X p)^2 ∂P)=1 :=
    (hXlaw.integral_comp (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop)).trans hn₂
  have hY₂ : (∫ p,(Y p)^2 ∂P)=1 :=
    (hYlaw.integral_comp (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop)).trans
      integral_standardGaussian_sq
  have hlX := memLp_two_of_second_moment_one hX hX₂
  have hlY := memLp_two_of_second_moment_one hY hY₂
  let s := Real.sqrt (d:ℝ)
  have hs : 0<s := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hd)
  have he : (@finiteBlockTotalError d) = fun p => s*(X p-Y p) := by
    funext p
    unfold finiteBlockTotalError
    change _ = s*((∑ i,p.1 i)/s-(∑ i,p.2 i)/s)
    rw [Finset.sum_sub_distrib]
    field_simp [hs.ne']
  refine ⟨he.symm ▸ ((hlX.sub hlY).const_mul s),?_,?_⟩
  · rw [he,integral_const_mul,integral_sub (hlX.integrable (by norm_num))
      (hlY.integrable (by norm_num)),hX₁,hY₁,sub_self,mul_zero]
  · simp only [he,mul_pow,show s^2=(d:ℝ) from Real.sq_sqrt (Nat.cast_nonneg _),integral_const_mul]
    rfl

end KacLimitSet2611

