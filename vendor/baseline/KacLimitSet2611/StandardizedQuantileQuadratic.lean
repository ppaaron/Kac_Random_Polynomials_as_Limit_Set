import KacLimitSet2611.StandardizedConvolutionCDFRate
import KacLimitSet2611.SumLawMomentBound
import KacLimitSet2611.QuantileCentralCoupling
import KacLimitSet2611.QuadraticCouplingMomentBound
import KacLimitSet2611.StandardGaussianTail

/-! A polynomial quadratic transport bound for the quantile coupling of a
normalized coefficient sum with a standard normal. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option maxHeartbeats 1000000

namespace KacLimitSet2611

theorem exists_standardized_quantile_quadratic_rate
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ C > (0:ℝ), ∀ n > (0:ℕ),
      (∫ u, (cdfQuantile (normalizedConvolutionLaw ν n) u-cdfQuantile (gaussianReal 0 1) u)^2
          ∂openUnitUniform) ≤ C*(n:ℝ)^(-1/128:ℝ) := by
  obtain ⟨D,hD,hGap⟩ := exists_standardized_convolution_cdf_gaussian_rate hExp hmean hsq
  obtain ⟨B,hB,hFourth⟩ := exists_uniform_normalizedConvolutionLaw_fourth hExp hmean
  let G := gaussianReal 0 1
  let Y := cdfQuantile G
  let X (n : ℕ) := cdfQuantile (normalizedConvolutionLaw ν n)
  let μ := openUnitUniform
  let p := standardGaussianDensityPeak
  let K := 8*(B + ∫ x : ℝ,x^4 ∂G)
  have hK : 0 ≤ K := by
    have hI : 0≤ ∫ x : ℝ,x^4 ∂G := integral_nonneg (fun _ => by positivity)
    exact mul_nonneg (by norm_num) (add_nonneg hB.le hI)
  have hp : 0 < p := standardGaussianDensityPeak_pos
  have hXm (n : ℕ) : Measurable (X n) := measurable_cdfQuantile _
  have hYm : Measurable Y := measurable_cdfQuantile _
  have hXmap (n : ℕ) : μ.map (X n)=normalizedConvolutionLaw ν n := map_cdfQuantile_openUnitUniform _
  have hYmap : μ.map Y=G := map_cdfQuantile_openUnitUniform _
  have hpow : Measurable (fun x : ℝ => x^4) := by fun_prop
  have hFour (n : ℕ) (hn : 0 < n) :
      Integrable (fun u => (X n u-Y u)^4) μ ∧ (∫ u,(X n u-Y u)^4 ∂μ)≤K := by
    obtain ⟨hI,hBd⟩ := hFourth n hn
    have hXi : Integrable ((fun x : ℝ => x^4) ∘ X n) μ := by
      rw [← integrable_map_measure hpow.aestronglyMeasurable (hXm n).aemeasurable,hXmap]
      exact hI
    have hYi : Integrable ((fun x : ℝ => x^4) ∘ Y) μ := by
      rw [← integrable_map_measure hpow.aestronglyMeasurable hYm.aemeasurable,hYmap]
      exact hasAbsoluteExponentialMoment_integrable_pow hasAbsoluteExponentialMoment_standardGaussian 4
    obtain ⟨h4,hb⟩ := integrable_sub_pow_four_and_bound (hXm n) hYm hXi hYi
    refine ⟨h4,hb.trans ?_⟩
    have hMX := integral_map (μ:=μ) (hXm n).aemeasurable hpow.aestronglyMeasurable
    have hMY := integral_map (μ:=μ) hYm.aemeasurable hpow.aestronglyMeasurable
    rw [hXmap] at hMX
    rw [hYmap] at hMY
    rw [←hMX,←hMY]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hBd _) (by norm_num)
  let L (n : ℕ) := Real.log (n:ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hExp0 : Tendsto (fun z : ℝ => (2*D/p)*Real.exp (-z/16)) atTop (𝓝 0) := by
    have ht : Tendsto (fun z : ℝ => -z/16) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const (show (0:ℝ) < 16 by norm_num)
    simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul (2*D/p)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hL.eventually (eventually_ge_atTop (32:ℝ))).and
      ((hExp0.comp hL).eventually (eventually_le_nhds zero_lt_one)))
  let C := max (((2*D/p)^2)+2+K) ((1+K)*Real.exp (L N/128))
  have hC : 0<C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨h4,h4b⟩ := hFour n hn
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hLn : 0 ≤ L n := Real.log_natCast_nonneg n
  have hRate : (n:ℝ)^(-1/128:ℝ)=Real.exp (- L n/128) := by
    rw [Real.rpow_def_of_pos hnR]
    congr 1
    unfold L
    ring
  change (∫ u,(X n u-Y u)^2 ∂μ) ≤ C*(n:ℝ)^(-1/128:ℝ)
  rw [hRate]
  by_cases hlarge : N ≤ n
  · obtain ⟨hL0,he0⟩ := hN n hlarge
    let R := Real.sqrt (L n/32)
    let s := p*Real.exp (-(R+1)^2/2)
    let δ := D*Real.exp (-L n/8)
    let e := (2*D/p)*Real.exp (-L n/16)
    let M := Real.exp (L n/256)
    let Bad := {u | R < |Y u|}
    have hR : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith only [hL0])
    have hR2 : R^2=L n/32 := Real.sq_sqrt (by positivity)
    have hS : 0 < s := by unfold s; positivity
    have hδ : 0 < δ := by unfold δ; positivity
    have hs0 : p*Real.exp (-L n/16) ≤ s := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply Real.exp_le_exp.mpr
      have h := pow_le_pow_left₀ (show 0 ≤ R+1 by linarith only [hR])
        (show R+1≤2*R by linarith only [hR]) 2
      rw [mul_pow,hR2] at h
      nlinarith only [h]
    have hδe : 2*δ = e*(p*Real.exp (-L n/16)) := by
      unfold δ e
      calc
        _ = 2*D*(Real.exp (-L n/16)*Real.exp (-L n/16)) := by
          rw [← Real.exp_add,show -L n/16 + -L n/16 = -L n/8 by ring]
          ring
        _ = _ := by field_simp [hp.ne']
    have he1 : e ≤ 1 := he0
    have hδs : 2*δ ≤ s := by
      rw [hδe]
      exact (mul_le_of_le_one_left (by positivity) he1).trans hs0
    have he : 0 ≤ e := by unfold e; positivity
    have hbound (u : ℝ) (hu : u∉Bad) : |X n u-Y u|≤e := by
      by_cases hU : u∈Ioo (0:ℝ) 1
      · have hCent : Y u∈Icc (-R) R := abs_le.mp (not_lt.mp hu)
        have hc := abs_cdfQuantile_sub_le_of_central_slope (ν:=normalizedConvolutionLaw ν n)
          continuous_cdf_standardGaussian hU hδ hS hδs
          (fun x => by
            have h := hGap n hn x
            change _ ≤ δ
            unfold δ
            rw [Real.rpow_def_of_pos hnR,show Real.log (n:ℝ)*(-1/8:ℝ) = -L n/8 by unfold L; ring] at h
            exact h)
          (fun x hx y hy hxy => by
            have hx' : x∈Icc (-(R+1)) (R+1) := by rwa [show -(R+1) = -R-1 by ring]
            have hy' : y∈Icc (-(R+1)) (R+1) := by rwa [show -(R+1) = -R-1 by ring]
            exact cdf_standardGaussian_sub_ge hx' hy' hxy) hCent
        exact hc.trans ((div_le_iff₀ hS).mpr
          (hδe.trans_le (mul_le_mul_of_nonneg_left hs0 he)))
      · simpa only [X,Y,cdfQuantile,if_neg hU,sub_self,abs_zero] using he
    have hBad : MeasurableSet Bad := measurableSet_lt measurable_const hYm.abs
    have hTail : μ.real Bad ≤ 2*Real.exp (-L n/64) := by
      have hmeas : MeasurableSet {z : ℝ | R < |z|} := measurableSet_lt measurable_const measurable_id.abs
      have hm := congrArg (fun m : Measure ℝ => m.real {z | R < |z|}) hYmap
      change (μ.map Y).real {z | R < |z|} = G.real {z | R < |z|} at hm
      rw [measureReal_def,Measure.map_apply hYm hmeas] at hm
      change μ.real Bad = G.real {z | R < |z|} at hm
      rw [hm]
      simpa only [hR2,show -(L n/32)/2 = -L n/64 by ring] using
        standardGaussian_real_abs_gt_le (show 0 ≤ R by linarith only [hR])
    have hM : 0 < M := Real.exp_pos _
    have hQuad := quadratic_coupling_error_le_of_exception (hXm n) hYm h4 Bad hBad hM hbound
    have hT : M^2 = Real.exp (L n/128) := by
      unfold M
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    have hRat : 1/M^2 = Real.exp (-L n/128) := by
      rw [hT,one_div,← Real.exp_neg]
      congr 1
      ring
    have hErr : e^2 ≤ (2*D/p)^2*Real.exp (-L n/128) := by
      unfold e
      rw [mul_pow,← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by norm_num; linarith only [hLn])) (sq_nonneg _)
    have hBH : M^2*μ.real Bad ≤ 2*Real.exp (-L n/128) := calc
      _ ≤ M^2*(2*Real.exp (-L n/64)) := mul_le_mul_of_nonneg_left hTail (sq_nonneg _)
      _ = _ := by
        rw [hT,mul_left_comm,← Real.exp_add]
        congr 2
        ring
    have h4H : (∫ u,(X n u-Y u)^4 ∂μ)/M^2 ≤ K*Real.exp (-L n/128) := calc
      _ ≤ K/M^2 := div_le_div_of_nonneg_right h4b (sq_nonneg _)
      _ = _ := by rw [← mul_one_div, hRat]
    refine hQuad.trans ((add_le_add (add_le_add hErr hBH) h4H).trans ?_)
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hBound := quadratic_coupling_error_le_of_exception (hXm n) hYm h4
      Set.univ MeasurableSet.univ (show 0 < (1:ℝ) by norm_num) (e:=0)
      (fun u h => (h (Set.mem_univ u)).elim)
    have hBound' : (∫ u,(X n u-Y u)^2 ∂μ)≤1+K := by
      norm_num [probReal_univ] at hBound
      exact hBound.trans (add_le_add_right h4b 1)
    have hlog : L n ≤ L N := Real.log_le_log hnR (Nat.cast_le.mpr (le_of_lt (lt_of_not_ge hlarge)))
    refine hBound'.trans ?_
    calc
      _ = (1+K)*Real.exp (0:ℝ) := by rw [Real.exp_zero,mul_one]
      _ ≤ (1+K)*Real.exp (L N/128 + -(L n)/128) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hlog])) (by positivity)
      _ = ((1+K)*Real.exp (L N/128))*Real.exp (-L n/128) := by rw [Real.exp_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end KacLimitSet2611

