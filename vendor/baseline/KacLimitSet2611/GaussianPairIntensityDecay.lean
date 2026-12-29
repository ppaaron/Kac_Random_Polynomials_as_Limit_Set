import KacLimitSet2611.GaussianFirstMoment
import KacLimitSet2611.GaussianOneSiteRegression

/-! The order-two intensity differs from the product of the first
intensities by an integrable function of the separation. -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators ENNReal

namespace KacLimitSet2611

theorem tanh_sq_add_sech_sq (x : ℝ) :
    Real.tanh x^2+((Real.cosh x)⁻¹)^2=1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have h := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']
  linarith

theorem one_sub_abs_tanh_le_sech (x : ℝ) : 1-|Real.tanh x|≤(Real.cosh x)⁻¹ := by
  let t := |Real.tanh x|
  let r := (Real.cosh x)⁻¹
  have ht : 0≤t := abs_nonneg _
  have ht₁ : t≤1 := (Real.abs_tanh_lt_one x).le
  have hr : 0≤r := inv_nonneg.mpr (Real.cosh_pos _).le
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have he : t^2+r^2=1 := by unfold t r; rw [sq_abs,tanh_sq_add_sech_sq]
  nlinarith only [he,mul_nonneg ht (sub_nonneg.mpr ht₁),mul_nonneg hr (sub_nonneg.mpr hr₁)]

theorem exists_gaussianPairAbsMoment_decay :
    ∃ C≥(0:ℝ), ∀ u v : ℝ,
      |(∫ ω, |gaussianRegularProcess u ω| * |gaussianRegularProcess v ω|
        ∂gaussianCoefficientMeasure)-2/Real.pi|≤C*sechCovariance v u := by
  let ν := gaussianReal 0 1
  let c := (Real.sqrt (2*Real.pi))⁻¹
  let B := ∫ x : ℝ, |x|^2 ∂ν
  have hB : 0≤B := integral_nonneg (fun _ => sq_nonneg _)
  have hπ : 0≤2/Real.pi := by positivity
  refine ⟨B+2/Real.pi,add_nonneg hB hπ,?_⟩
  intro u v
  let μ := ν.prod gaussianCoefficientMeasure
  let r := sechCovariance v u
  let σ := Real.tanh (v-u)
  let z (p : ℝ × (ℕ → ℝ)) := gaussianRegularProcess v p.2
  let F (p : ℝ × (ℕ → ℝ)) := |p.1| * |r*p.1+σ*z p|
  let G (p : ℝ × (ℕ → ℝ)) := |p.1| * |z p|
  let H (p : ℝ × (ℕ → ℝ)) := |p.1|^2
  have hr : 0≤r := inv_nonneg.mpr (Real.cosh_pos _).le
  have hr' : r≤1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have hσ : |σ|≤1 := (Real.abs_tanh_lt_one _).le
  have hσr : 1-|σ|≤r := one_sub_abs_tanh_le_sech _
  have hI := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hI₂ : Integrable (fun x : ℝ => |x|^2) ν := by
    simpa only [Real.norm_eq_abs,id_eq] using hI.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hI₁ : Integrable (fun x : ℝ => |x|) ν := by
    simpa only [Real.norm_eq_abs,id_eq] using (hI.integrable (by norm_num)).norm
  have hJ : Integrable (fun ω => |gaussianRegularProcess v ω|) gaussianCoefficientMeasure := by
    have hLaw := gaussianRegularProcess_standardLaw v
    change Integrable (abs ∘ gaussianRegularProcess v) _
    rw [←integrable_map_measure continuous_abs.aestronglyMeasurable hLaw.aemeasurable,hLaw.map_eq]
    exact hI₁
  have hG : Integrable G μ := hI₁.mul_prod hJ
  have hH : Integrable H μ := hI₂.comp_fst _
  have hF : Integrable F μ := by
    have hz : Measurable z := (measurable_gaussianRegularProcess v).comp measurable_snd
    have hZ : Measurable (fun p : ℝ × (ℕ → ℝ) => r*p.1+σ*z p) :=
      (measurable_fst.const_mul r).add (hz.const_mul σ)
    have hF : Measurable F := measurable_fst.abs.mul hZ.abs
    apply (hH.add hG).mono' hF.aestronglyMeasurable
    apply ae_of_all
    intro p
    change ‖|p.1| * |r*p.1+σ*z p|‖ ≤ |p.1|^2+|p.1| * |z p|
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    have h₁ := mul_le_mul_of_nonneg_right hr' (abs_nonneg p.1)
    have h₂ := mul_le_mul_of_nonneg_right hσ (abs_nonneg (z p))
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg p.1)
    nlinarith only [h₃]
  have hsplit : (∫ ω, |gaussianRegularProcess u ω| * |gaussianRegularProcess v ω|
        ∂gaussianCoefficientMeasure)=(∫ p, F p ∂μ) := by
    have h := integral_gaussianPath_eq_oneSite_reconstruction u
      (F := fun f => |f u| * |f v|) ((measurable_pi_apply u).abs.mul (measurable_pi_apply v).abs)
    simpa only [gaussianOneSiteReconstruction,sub_self,sechCovariance_self,Real.tanh_zero,zero_mul,
      add_zero,one_mul,F,r,σ,z,μ,ν] using h
  have hGmean : (∫ p, G p ∂μ)=2/Real.pi := by
    have hLaw := gaussianRegularProcess_standardLaw v
    have h := (integral_map hLaw.aemeasurable continuous_abs.aestronglyMeasurable).symm
    rw [hLaw.map_eq,integral_abs_standardGaussian] at h
    unfold G μ z
    rw [integral_prod_mul (fun x : ℝ => |x|) (fun a => |gaussianRegularProcess v a|),h]
    unfold ν
    rw [integral_abs_standardGaussian]
    change (2*c)*(2*c)=2/Real.pi
    have he : c^2=(2*Real.pi)⁻¹ := by
      unfold c
      rw [inv_pow,Real.sq_sqrt (by positivity)]
    rw [show (2*c)*(2*c)=4*c^2 by ring,he]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hHmean : (∫ p, H p ∂μ)=B := by
    unfold H μ
    rw [integral_fun_fst (fun x : ℝ => |x|^2),probReal_univ,one_smul]
  have hpt (p : ℝ × (ℕ → ℝ)) : |F p-G p|≤r*(H p+G p) := by
    change abs (|p.1| * |r*p.1+σ*z p| - |p.1| * |z p|) ≤ _
    rw [←mul_sub,abs_mul,abs_abs]
    have h₁ : abs (|r*p.1+σ*z p| - |σ*z p|) ≤ r * |p.1| := by
      calc
        _ ≤ |r*p.1| := by simpa only [add_sub_cancel_right] using
          abs_abs_sub_abs_le_abs_sub (r*p.1+σ*z p) (σ*z p)
        _ = _ := by rw [abs_mul,abs_of_nonneg hr]
    have h₂ : abs (|σ*z p| - |z p|) ≤ r * |z p| := by
      rw [abs_mul,show |σ| * |z p| - |z p|=(|σ|-1)*|z p| by ring,
        abs_mul,abs_of_nonpos (sub_nonpos.mpr hσ),
        neg_sub,abs_abs]
      exact mul_le_mul_of_nonneg_right hσr (abs_nonneg _)
    have h := (abs_sub_le _ (abs (σ*z p)) _).trans (add_le_add h₁ h₂)
    calc
      _ ≤ |p.1| * (r * |p.1| + r * |z p|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by unfold H G; ring
  rw [hsplit,←hGmean,←integral_sub hF hG]
  calc
    _ ≤ ∫ p, |F p-G p| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun p => F p-G p)
    _ ≤ ∫ p, r*(H p+G p) ∂μ := integral_mono (hF.sub hG).abs ((hH.add hG).const_mul _) hpt
    _ = _ := by rw [integral_const_mul,integral_add hH hG,hHmean,hGmean]; ring

theorem exists_gaussianHammersleyIntensity_order_two_decay :
    ∃ C≥(0:ℝ), ∀ u : Fin 2 → ℝ,
      |gaussianHammersleyIntensity u-(1/Real.pi)^2|≤C*sechCovariance (u 1) (u 0) := by
  obtain ⟨C,hC,h⟩ := exists_gaussianPairAbsMoment_decay
  let c := (Real.sqrt (2*Real.pi))⁻¹
  let m := 2/Real.pi
  have hm : 0 ≤ m := by unfold m; positivity
  refine ⟨c^2*(C+m),mul_nonneg (sq_nonneg _) (add_nonneg hC hm),?_⟩
  intro u
  let r := sechCovariance (u 1) (u 0)
  let t := |Real.tanh (u 1-u 0)|
  let Q := gaussianValueAbsProductMoment u
  have hr : 0≤r := inv_nonneg.mpr (Real.cosh_pos _).le
  have ht : 0≤t := abs_nonneg _
  have ht' : t≤1 := (Real.abs_tanh_lt_one _).le
  have hrt : 1-t≤r := one_sub_abs_tanh_le_sech _
  have hQ : |Q-m|≤C*r := by
    simp only [Q,m,r,gaussianValueAbsProductMoment,Fin.prod_univ_two]
    exact h (u 0) (u 1)
  have hdet : (sechCovarianceMatrix u).det=t^2 := by
    rw [Matrix.det_fin_two]
    simp only [sechCovarianceMatrix,sechCovariance_self,
      sechCovariance_comm (u 0) (u 1),←pow_two]
    unfold t
    rw [sq_abs]
    have hE := tanh_sq_add_sech_sq (u 1-u 0)
    unfold sechCovariance
    linarith only [hE]
  have he : c^2*m=(1/Real.pi)^2 := by
    unfold c m
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
  change |c^2*Real.sqrt (sechCovarianceMatrix u).det*Q-(1/Real.pi)^2|≤_
  rw [hdet,Real.sqrt_sq ht,←he]
  have hsplit : c^2*t*Q-c^2*m=c^2*(t*(Q-m)+(t-1)*m) := by ring
  rw [hsplit,abs_mul,abs_of_nonneg (sq_nonneg _)]
  change _ ≤ c^2*(C+m)*r
  rw [mul_assoc (c^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonpos (sub_nonpos.mpr ht'),neg_sub,abs_of_nonneg hm]
    have h₁ := mul_le_mul ht' hQ (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul_of_nonneg_right hrt hm
    linarith only [h₁,h₂])

end KacLimitSet2611
