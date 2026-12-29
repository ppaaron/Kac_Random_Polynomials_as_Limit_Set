import KacChapterSeven.PriorSupport

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem standard_background {K : ℕ} (hk : 1 ≤ K)
    (hA : 2*(|shift|+1) ≤ padScale K^4) (hl : padScale K^4 ≤ logHorizon (padIndex K))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hy : ∀ᵐ y ∂ν, 2*|y| ≤ padScale K^4)
    (hs : 2+2*(|shift|+1)^2 ≤ ∫ y, y^2 ∂ν)
    (hb : |(∫ y, y ∂ν)-shift| ≤ (K:ℝ)^(-(3/4):ℝ)) : BackgroundLaw K shift ν := by
  let H := padScale K^4
  let b := ∫ y, y ∂ν
  let V := ∫ y, (y-b)^2 ∂ν
  let a := Real.sqrt V
  have hH : 1 ≤ H := by unfold H; linarith [abs_nonneg shift]
  have h₁ : |b| ≤ |shift|+1 := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk : (1:ℝ) ≤ K)
      (by norm_num : -(3/4:ℝ) ≤ 0)
    linarith only [hb,h,abs_sub_abs_le_abs_sub b shift]
  have h₂ : ∀ᵐ y ∂ν, |y-b| ≤ H := by
    filter_upwards [hy] with y h
    unfold H
    linarith only [h,h₁,hA,abs_sub y b]
  have hi : Integrable (fun y => y) ν := by
    apply Integrable.of_bound (by fun_prop) H
    filter_upwards [hy] with y h
    rw [Real.norm_eq_abs]
    change 2*|y| ≤ H at h
    linarith
  have hj : Integrable (fun y => (y-b)^2) ν := by
    apply Integrable.of_bound (by fun_prop) (H^2)
    filter_upwards [h₂] with y h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have hV : 1 ≤ V := by
    have h : ∀ y : ℝ, y^2 ≤ 2*(y-b)^2+2*b^2 := fun y => by nlinarith [sq_nonneg (y-2*b)]
    have ht := integral_mono_of_nonneg (μ:=ν) (ae_of_all _ (fun y => sq_nonneg y))
      ((hj.const_mul 2).add (integrable_const (2*b^2))) (ae_of_all _ h)
    simp only [Pi.add_apply] at ht
    rw [integral_add (hj.const_mul _) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at ht
    have hb' := pow_le_pow_left₀ (abs_nonneg b) h₁ 2
    rw [sq_abs] at hb'
    unfold V
    linarith only [hs,ht,hb']
  have ha : 1 ≤ a := Real.one_le_sqrt.mpr hV
  have ha' := zero_lt_one.trans_le ha
  have ha₂ : a ≤ H := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hH,?_⟩
    have ht := integral_mono_ae hj (integrable_const (H^2)) (h₂.mono fun y h => by
      change (y-b)^2 ≤ H^2
      rw [←sq_abs (y-b)]; exact pow_le_pow_left₀ (abs_nonneg _) h _)
    rwa [integral_const,probReal_univ,one_smul] at ht
  let f (y : ℝ) := (y-b)/a
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨hy.mono (fun y h => by linarith [abs_nonneg y]),a,b,ha,ha₂,hb,ν.map f,
    Measure.isProbabilityMeasure_map hf.aemeasurable,⟨?_,?_,?_⟩,⟨by fun_prop,?_⟩⟩
  · apply (ae_map_iff hf.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
    filter_upwards [h₂] with y h
    unfold f
    rw [id_eq,abs_div,abs_of_pos ha']
    exact ((div_le_self (abs_nonneg _) ha).trans h).trans
      (hl.trans (le_self_pow₀ (hH.trans hl) (by decide)))
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    unfold f
    rw [integral_div,integral_sub hi (integrable_const b),integral_const,probReal_univ,one_smul]
    exact (show (b-b)/a=0 by ring)
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    unfold f
    simp_rw [div_pow]
    rw [integral_div,show a^2=V from Real.sq_sqrt (zero_le_one.trans hV)]
    exact div_self (zero_lt_one.trans_le hV).ne'
  · rw [Measure.map_map (by fun_prop) hf,show (fun x => a*x+b) ∘ f = id from by
      ext y
      simp [f,mul_div_cancel₀ _ ha'.ne'],Measure.map_id]

end KacChapterSeven
