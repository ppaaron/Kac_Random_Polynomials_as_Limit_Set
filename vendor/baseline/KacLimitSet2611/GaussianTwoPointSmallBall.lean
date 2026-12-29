import KacLimitSet2611.GaussianOneSiteRegression
import KacLimitSet2611.GaussianSmallBall
import KacLimitSet2611.GaussianZeroSeriesBridge
import KacLimitSet2611.SechFeatureDeriv

/-! Two-site small balls with the explicit inverse separation factor. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KacLimitSet2611

theorem real_tanh_le_one_mul_distance (u v : ℝ) : |Real.tanh v-Real.tanh u|≤|v-u| := by
  have hd (t : ℝ) : ‖deriv Real.tanh t‖≤1 := by
    rw [(hasDerivAt_tanh_reciprocal t).deriv,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (inv_le_one_of_one_le₀ (Real.one_le_cosh _))
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hasDerivAt_tanh_reciprocal t).differentiableAt) (fun t _ => hd t)
      (mem_univ u) (mem_univ v)

theorem real_tanh_lower_small {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) :
    (2/(Real.exp 2+1))*x≤Real.tanh x := by
  have hEq : Real.tanh x=(Real.exp (2*x)-1)/(Real.exp (2*x)+1) := by
    rw [Real.tanh_eq,Real.exp_neg,show 2*x=x+x by ring,Real.exp_add]
    have he := (Real.exp_pos x).ne'
    field_simp [he]
  have hp : 0<Real.exp (2*x)+1 := by positivity
  have hd : Real.exp (2*x)+1 ≤ Real.exp 2+1 :=
    add_le_add (Real.exp_le_exp.mpr (by linarith)) le_rfl
  rw [hEq,div_mul_eq_mul_div]
  calc
    _ ≤ (2*x)/(Real.exp (2*x)+1) := div_le_div_of_nonneg_left (by positivity) hp hd
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (2*x)]) hp.le

theorem exists_gaussianRegularProcess_pair_smallBall_real_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v ε : ℝ, u < v → v-u ≤ 1 → 0 ≤ ε →
      gaussianCoefficientMeasure.real {ω | |gaussianRegularProcess u ω| ≤ ε ∧
        |gaussianRegularProcess v ω| ≤ ε} ≤ C*ε^2/(v-u) := by
  let c := 2*(Real.sqrt (2*Real.pi))⁻¹
  let d := 2/(Real.exp 2+1)
  have hC : 0≤c := by dsimp only [c]; positivity
  have hd : 0<d := by dsimp only [d]; positivity
  refine ⟨2*c^2/d,by positivity,?_⟩
  intro u v ε huv hstep hε
  let X := gaussianRegularProcess u
  let Y := gaussianRegularProcess v
  let R := gaussianRegression [u] v
  let ρ := sechCovariance v u
  let σ := Real.tanh (v-u)
  let E := {ω | |X ω|≤ε ∧ |Y ω|≤ε}
  have hσ : 0<σ := by
    change 0<Real.tanh (v-u)
    rw [← Real.tanh_zero]
    exact real_tanh_strictMono (sub_pos.mpr huv)
  have hρ : |ρ|≤1 := by
    change |(Real.cosh (v-u))⁻¹|≤1
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
    exact (inv_le_one₀ (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
  have hR (ω : ℕ → ℝ) : R ω=Y ω-ρ*X ω := by
    change gaussianRegression [u] v ω=_
    rw [gaussianRegression_cons]
    simp [X,Y,ρ,gaussianRegression,sechRegressionResidual,sechRegressionCoefficient,sechRegressionFactor]
  let i : {v : ℝ // v∈[u]} := ⟨u,by simp⟩
  have hind : IndepFun X R gaussianCoefficientMeasure :=
    (gaussianRegression_independent_observations [u] (by simp)).symm.comp
      (measurable_pi_apply i) (measurable_pi_apply v)
  let B := Icc (-ε) ε
  let D := Icc (-(2*ε)) (2*ε)
  have hsub : E ⊆ X ⁻¹' B∩R ⁻¹' D := by
    rintro ω ⟨hx,hy⟩
    refine ⟨abs_le.mp hx,abs_le.mp ?_⟩
    rw [hR]
    calc
      _ ≤ |Y ω|+|ρ*X ω| := abs_sub _ _
      _ ≤ ε+1*ε := add_le_add hy (by
        rw [abs_mul]
        exact mul_le_mul hρ hx (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  let g (ω : ℕ → ℝ) := σ*Y ω
  have hmR := measurable_gaussianRegression [u] v
  have hmg : Measurable g := measurable_const.mul (measurable_gaussianRegularProcess v)
  have hmap : gaussianCoefficientMeasure.map R=gaussianCoefficientMeasure.map g := by
    have h := congrArg (Measure.map (fun f : ℝ→ℝ => f v))
      (gaussianRegression_map_eq_factored [u] (by simp))
    rw [Measure.map_map (measurable_pi_apply v) (measurable_pi_lambda _ (measurable_gaussianRegression [u])),
      Measure.map_map (measurable_pi_apply v)
        (measurable_pi_lambda _ (fun t => measurable_const.mul (measurable_gaussianRegularProcess t)))] at h
    simpa only [R,g,Y,σ,Function.comp_apply,sechRegressionFactor,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one] using h
  have hpre : g ⁻¹' D = {ω | |gaussianRegularProcess v ω|≤2*ε/σ} := by
    ext ω
    change (- (2*ε)≤σ*Y ω ∧ σ*Y ω≤2*ε) ↔ |Y ω|≤2*ε/σ
    rw [←abs_le,abs_mul,abs_of_pos hσ,le_div_iff₀ hσ,mul_comm]
  have h₂ : gaussianCoefficientMeasure (R ⁻¹' D) ≤ ENNReal.ofReal (c*(2*ε/σ)) := by
    rw [← Measure.map_apply hmR measurableSet_Icc,hmap,Measure.map_apply hmg measurableSet_Icc,hpre]
    exact gaussianRegularProcess_smallBall _ _ (by positivity)
  have h₁ : gaussianCoefficientMeasure (X ⁻¹' B) ≤ ENNReal.ofReal (c*ε) := by
    have he : X ⁻¹' B = {ω | |gaussianRegularProcess u ω|≤ε} := by
      ext ω
      exact abs_le.symm
    rw [he]
    exact gaussianRegularProcess_smallBall _ _ hε
  have hbound : gaussianCoefficientMeasure E ≤ ENNReal.ofReal ((c*ε)*(c*(2*ε/σ))) := by
    calc
      _ ≤ gaussianCoefficientMeasure (X ⁻¹' B∩R ⁻¹' D) := measure_mono hsub
      _ = gaussianCoefficientMeasure (X ⁻¹' B)*gaussianCoefficientMeasure (R ⁻¹' D) :=
        hind.measure_inter_preimage_eq_mul B D measurableSet_Icc measurableSet_Icc
      _ ≤ _ := by rw [ENNReal.ofReal_mul (mul_nonneg hC hε)]; exact mul_le_mul' h₁ h₂
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  apply h.trans
  have hσ' : d*(v-u) ≤ σ := real_tanh_lower_small (sub_nonneg.mpr huv.le) hstep
  calc
    _ = (2*c^2*ε^2)/σ := by ring
    _ ≤ (2*c^2*ε^2)/(d*(v-u)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hd (sub_pos.mpr huv)) hσ'
    _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]; ring

end KacLimitSet2611
