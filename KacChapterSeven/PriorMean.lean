import KacChapterSeven.PriorRemainder

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem symmetricPart_mean {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, x ∂symmetricPart a) = 0 := by
  let f (x : ℝ) := (ENNReal.ofReal ((1+|x|)^(-(1+alpha)))).toReal • x
  have he : (fun x => f (-x)) = fun x => -f x := by funext x; simp [f]
  have ht := intervalIntegral.integral_comp_neg (a:=-a) (b:=a) f
  rw [he,intervalIntegral.integral_neg,neg_neg] at ht
  rw [symmetricPart,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le ((neg_nonpos.mpr ha).trans ha)]
  change (∫ x in -a..a, f x) = 0
  linarith only [ht]

theorem prior_integral_succ (k : ℕ) :
    (∫ x, x ∂prior (k+1)) = (∫ x, x ∂prior k) + normalizer*(1/2)/scale k := by
  have hs := zero_lt_one.trans_le (scale_one_le k)
  have hi := outwardY_first.mono_measure (prior_dominated k)
  have hj := outwardY_first.mono_measure ((Measure.le_add_left (ν':=prior k)
    (le_refl ((rawOutward univ)⁻¹ • outwardLayer k))).trans
    ((prior_succ k).symm.le.trans (prior_dominated (k+1))))
  have hf {μ : Measure ℝ} (h : Integrable weight μ) : Integrable (fun x => x) μ :=
    h.mono' measurable_id.aestronglyMeasurable (ae_of_all _ (fun x => by simp [weight]))
  rw [prior_succ,integral_add_measure hi hj,integral_smul_measure,outwardLayer,
    integral_smul_measure,integral_add_measure (hf (symmetric_weight_integrable _))
    (hf (positive_weight_integrable _)),symmetricPart_mean hs.le,positivePart_mean,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,smul_eq_mul,normalizer]
  ring

def massError := rateConstant + (normalizer+priorRemainder)
def meanError := 2*(priorRemainder+normalizer+massError*|shift|)

theorem massError_pos : 0 < massError :=
  add_pos rateConstant_pos (add_pos normalizer_pos priorRemainder_pos)

theorem meanError_pos : 0 < meanError :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (add_pos priorRemainder_pos normalizer_pos)
    (mul_nonneg massError_pos.le (abs_nonneg _)))

theorem prior_mass_bound {k : ℕ} (hk : 16000 ≤ scale k) :
    1 - priorMass k ≤ massError/scale k := by
  have hs := zero_lt_one.trans_le (scale_one_le k)
  have h := prior_mass_lower hk
  unfold massError
  rw [add_div]
  unfold layerClock at h
  linarith only [h,div_le_div_of_nonneg_left (add_pos normalizer_pos priorRemainder_pos).le hs
    (show scale k ≤ height k by unfold height; linarith only [Real.add_one_le_exp (scale k)])]

theorem prior_half : ∀ᶠ k in atTop, 1/2 ≤ priorMass k := by
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (max 16000 (2*massError)))]
    with k h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have hl : massError/scale k ≤ 1/2 :=
    (div_le_iff₀ (by linarith : 0 < scale k)).mpr (by linarith)
  linarith only [hl,prior_mass_bound h₁]

theorem prior_mean_bound {k : ℕ} (hk : 16000 ≤ scale k) (hp : 1/2 ≤ priorMass k) :
    |(∫ x, x ∂priorLaw k) - shift| ≤ meanError/scale k := by
  have hs : 0 < scale k := by linarith
  have hp' : 0 < priorMass k := by linarith
  have hh : scale k ≤ height k := by unfold height; linarith [Real.add_one_le_exp (scale k)]
  have h := prior_remainder hk measurable_id (fun x => by simp [weight])
  simp only [id_eq,prior_integral_succ] at h
  have hx : (∫ x, x ∂prior k) = priorMass k*(∫ x, x ∂priorLaw k) := by
    conv_lhs => rw [←priorLaw_eq hp',integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_ofReal hp'.le]
  rw [hx] at h
  have hu := h.trans (div_le_div_of_nonneg_left priorRemainder_pos.le hs hh)
  have ht := mul_le_mul_of_nonneg_right (prior_mass_bound hk) (abs_nonneg shift)
  have h₁ : |(1-priorMass k)*shift| ≤ massError/scale k*|shift| := by
    rwa [abs_mul,abs_of_nonneg (sub_nonneg.mpr (priorMass_le k))]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<1/2)
  apply (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
  rw [←abs_of_pos hp',←abs_mul]
  rw [meanError,mul_div_assoc,add_div,add_div,mul_div_right_comm _ |shift|]
  have hn := div_pos normalizer_pos hs
  change |shift - _| ≤ _ at hu
  rw [mul_div_right_comm normalizer] at hu
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp h₁).1,
    (abs_le.mp h₁).2,hn]

end KacChapterSeven
