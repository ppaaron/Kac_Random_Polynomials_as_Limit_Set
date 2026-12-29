import KacFiniteMomentLimitSet.UniformFractionalCDF
import KacLimitSet2611.FractionalQuantileQuadraticRate

set_option autoImplicit false

/-! Uniform quadratic transport under a common fractional-moment bound.
The Gaussian exceptional-tail argument uses only the CDF constant and the
equal unit second moments. The cutoff and the law can therefore vary. -/

open Filter MeasureTheory ProbabilityTheory Set KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem unitSecondMomentDifference_le_four
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hsX : (∫ ω,(X ω)^2 ∂μ)=1) (hsY : (∫ ω,(Y ω)^2 ∂μ)=1) :
    (∫ ω,(X ω-Y ω)^2 ∂μ) ≤ 4 := by
  have hA : Integrable (fun ω => 2*(X ω)^2) μ := hX.integrable_sq.const_mul 2
  have hB : Integrable (fun ω => 2*(Y ω)^2) μ := hY.integrable_sq.const_mul 2
  have h := integral_mono (show Integrable (fun ω => (X ω-Y ω)^2) μ from
    (hX.sub hY).integrable_sq) (hA.add hB)
    (fun ω => show (X ω-Y ω)^2 ≤ 2*(X ω)^2 +2*(Y ω)^2 by nlinarith [sq_nonneg (X ω+Y ω)])
  change _ ≤ (∫ ω, 2*(X ω)^2+2*(Y ω)^2 ∂μ) at h
  rw [integral_add hA hB,integral_const_mul,integral_const_mul,hsX,hsY] at h
  norm_num at h
  exact h

theorem uniform_quantile_rate_of_cdf_rate
    {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      (∀ n > (0 : ℕ), ∀ z : ℝ,
        |cdf (normalizedConvolutionLaw ν n) z - cdf (gaussianReal 0 1) z| ≤ D * (n : ℝ) ^ (-γ / 8)) →
      ∀ n > (0 : ℕ),
        (∫ u, (cdfQuantile (normalizedConvolutionLaw ν n) u - cdfQuantile (gaussianReal 0 1) u) ^ 2
          ∂openUnitUniform) ≤ C * (n : ℝ) ^ (-γ / 256) := by
  let G := gaussianReal 0 1
  let Y := cdfQuantile G
  let μ := openUnitUniform
  let p := standardGaussianDensityPeak
  let d := γ/8
  let L (n : ℕ) := Real.log (n:ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : 0<p := standardGaussianDensityPeak_pos
  have hYm : Measurable Y := measurable_cdfQuantile _
  have hYlaw : HasLaw Y G μ := ⟨hYm.aemeasurable,map_cdfQuantile_openUnitUniform _⟩
  have hSqY : (∫ u,(Y u)^2 ∂μ)=1 :=
    (hYlaw.integral_comp (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop)).trans
      integral_standardGaussian_sq
  have hLy := memLp_two_of_second_moment_one hYm hSqY
  have hG₄ := hasAbsoluteExponentialMoment_integrable_pow hasAbsoluteExponentialMoment_standardGaussian 4
  have hY₄ : Integrable (fun u => (Y u)^4) μ := by
    change Integrable (fun x : ℝ => x^4) G at hG₄
    rw [← hYlaw.map_eq] at hG₄
    exact hG₄.comp_measurable hYm
  let K := ∫ u,(Y u)^4 ∂μ
  have hK : 0≤K := integral_nonneg (fun _ => by positivity)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hDL : Tendsto (fun n : ℕ => d*L n) atTop atTop := hL.const_mul_atTop hd
  have hError : Tendsto (fun n : ℕ => (2*D/p)*Real.exp (-(d*L n)/2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => -(d*L n)/2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hDL).atBot_div_const (by norm_num)
    simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul (2*D/p)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hDL.eventually (eventually_ge_atTop (4:ℝ))).and
      (hError.eventually (eventually_le_nhds zero_lt_one)))
  let A := 2*(2*D/p)+1+3*(2+K)
  let C := max A (4*Real.exp (d*L N/32))
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨C,hA.trans_le (le_max_left _ _),?_⟩
  intro ν _ hmean hsq hGap
  let X (n : ℕ) := cdfQuantile (normalizedConvolutionLaw ν n)
  have hXm (n : ℕ) : Measurable (X n) := measurable_cdfQuantile _
  have hXlaw (n : ℕ) : HasLaw (X n) (normalizedConvolutionLaw ν n) μ :=
    ⟨(hXm n).aemeasurable,map_cdfQuantile_openUnitUniform _⟩
  intro n hn
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hLn : 0 ≤ L n := Real.log_natCast_nonneg n
  have hnonneg : 0 ≤ d*L n := mul_nonneg hd.le hLn
  have hRate : (n:ℝ)^(-γ/256)=Real.exp (-(d*L n)/32) := by
    rw [Real.rpow_def_of_pos hn₀]
    congr 1
    dsimp [L,d]
    ring
  have hSqX : (∫ u,(X n u)^2 ∂μ)=1 :=
    ((hXlaw n).integral_comp (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop)).trans
      (normalizedConvolutionLaw_unit_moments hmean hsq hn).2.2
  have hLx := memLp_two_of_second_moment_one (hXm n) hSqX
  change (∫ u,(X n u-Y u)^2 ∂μ) ≤ C*(n:ℝ)^(-γ/256)
  rw [hRate]
  by_cases hnN : N ≤ n
  · obtain ⟨hl₄,he₁⟩ := hN n hnN
    let R := Real.sqrt (d*L n/4)
    let s := p*Real.exp (-(R+1)^2/2)
    let a := D*Real.exp (-(d*L n))
    let e := (2*D/p)*Real.exp (-(d*L n)/2)
    let t := Real.exp (-(d*L n)/32)
    let M := Real.exp (d*L n/32)
    let E := {u | R < |Y u|}
    have hR : 1≤R := Real.one_le_sqrt.mpr (by linarith only [hl₄])
    have hR2 : R^2=d*L n/4 := Real.sq_sqrt (by positivity)
    have hS : 0<s := by dsimp [s]; positivity
    have ha : 0<a := by dsimp [a]; positivity
    have he : 0≤e := by dsimp [e]; positivity
    have ht : 0<t := Real.exp_pos _
    have ht₁ : t≤1 := Real.exp_le_one_iff.mpr (by linarith only [hnonneg])
    have hs₁ : p*Real.exp (-(d*L n)/2) ≤ s := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply Real.exp_le_exp.mpr
      have h := pow_le_pow_left₀ (show 0 ≤ R+1 by linarith only [hR])
        (show R+1≤2*R by linarith only [hR]) 2
      rw [mul_pow,hR2] at h
      nlinarith only [h]
    have hae : 2*a = e*(p*Real.exp (-(d*L n)/2)) := by
      unfold a e
      calc
        _ = 2*D*(Real.exp (-(d*L n)/2)*Real.exp (-(d*L n)/2)) := by
          rw [← Real.exp_add,show -(d*L n)/2 + -(d*L n)/2 = -(d*L n) by ring]
          ring
        _ = _ := by field_simp [hp.ne']
    have has : 2*a ≤ s := by
      rw [hae]
      exact (mul_le_of_le_one_left (by positivity) (show e≤1 from he₁)).trans hs₁
    have hbound (u : ℝ) (hu : u∉E) : |X n u-Y u|≤e := by
      by_cases hU : u∈Ioo (0:ℝ) 1
      · have hCent : Y u∈Icc (-R) R := abs_le.mp (not_lt.mp hu)
        have hc := abs_cdfQuantile_sub_le_of_central_slope (ν:=normalizedConvolutionLaw ν n)
          continuous_cdf_standardGaussian hU ha hS has
          (fun x => by
            have h := hGap n hn x
            change _ ≤ a
            unfold a
            rw [Real.rpow_def_of_pos hn₀,show Real.log (n:ℝ)*(-γ/8)= -(d*L n) by
              dsimp [L,d]; ring] at h
            exact h)
          (fun x hx y hy hxy => by
            have hx' : x∈Icc (-(R+1)) (R+1) := by rwa [show -(R+1) = -R-1 by ring]
            have hy' : y∈Icc (-(R+1)) (R+1) := by rwa [show -(R+1) = -R-1 by ring]
            exact cdf_standardGaussian_sub_ge hx' hy' hxy) hCent
        exact hc.trans ((div_le_iff₀ hS).mpr
          (hae.trans_le (mul_le_mul_of_nonneg_left hs₁ he)))
      · simpa only [X,Y,cdfQuantile,if_neg hU,sub_self,abs_zero] using he
    have hE : MeasurableSet E := measurableSet_lt measurable_const hYm.abs
    have hTail : μ.real E ≤ 2*Real.exp (-(d*L n)/8) := by
      have hevent : MeasurableSet {z : ℝ | R < |z|} := measurableSet_lt measurable_const measurable_id.abs
      have hh := (show MeasurePreserving Y μ G from ⟨hYm,hYlaw.map_eq⟩).measureReal_preimage
        hevent.nullMeasurableSet
      change μ.real E=G.real {z | R < |z|} at hh
      rw [hh]
      simpa only [hR2,show -(d*L n/4)/2 = -(d*L n)/8 by ring] using
        standardGaussian_real_abs_gt_le (show 0≤R by linarith only [hR])
    have hM₂ : M^2 = Real.exp (d*L n/16) := by
      unfold M
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    have ht₂ : t^2 = Real.exp (-(d*L n)/16) := by
      unfold t
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    have hInv : 1/M^2=t^2 := by
      rw [hM₂,ht₂,one_div,← Real.exp_neg]
      congr 1
      ring
    have htM : M^2*μ.real E ≤ 2*t^2 := calc
      _ ≤ M^2*(2*Real.exp (-(d*L n)/8)) := mul_le_mul_of_nonneg_left hTail (sq_nonneg M)
      _ = _ := by
        rw [hM₂,ht₂,mul_left_comm,← Real.exp_add]
        congr 2
        ring
    have hRest := setIntegral_sq_le_of_fourth hYm hY₄ hE (Real.exp_pos (d*L n/32))
    have hRest' : (∫ u in E,(Y u)^2 ∂μ) ≤ (2+K)*t^2 := by
      change _ ≤ M^2*μ.real E+K/M^2 at hRest
      rw [← mul_one_div K,hInv] at hRest
      exact hRest.trans ((add_le_add_left htM (K*t^2)).trans_eq (by ring))
    have heB : e≤(2*D/p)*t := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [hnonneg])) (by positivity)
    have htB : (2+t⁻¹)*((2+K)*t^2) ≤ 3*(2+K)*t := by
      have hEq : t⁻¹*t^2=t := by field_simp [ht.ne']
      have hSq : t^2≤t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
      calc
        _ = (2+K)*(2*t^2+t) := by
          rw [show (2+t⁻¹)*((2+K)*t^2)=(2+K)*(2*t^2+t⁻¹*t^2) by ring,hEq]
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hSq (show 0≤2+K by positivity)]
    have h := quadratic_coupling_le_of_equal_unit_second_moments hLx hLy hSqX hSqY
      hE he ht hbound
    have hR' := (mul_le_mul_of_nonneg_left hRest' (show 0≤2+t⁻¹ by positivity)).trans htB
    have hBound : (∫ u,(X n u-Y u)^2 ∂μ) ≤ A*t := by
      apply h.trans
      dsimp [A]
      nlinarith only [heB,hR']
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  · have hBasic := unitSecondMomentDifference_le_four hLx hLy hSqX hSqY
    have hlog : L n ≤ L N := Real.log_le_log hn₀ (Nat.cast_le.mpr (le_of_lt (lt_of_not_ge hnN)))
    refine hBasic.trans ?_
    calc
      _ = 4*Real.exp (0:ℝ) := by rw [Real.exp_zero,mul_one]
      _ ≤ 4*Real.exp (d*L N/32 + -(d*L n)/32) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hlog hd.le])) (by norm_num)
      _ = (4*Real.exp (d*L N/32))*Real.exp (-(d*L n)/32) := by rw [Real.exp_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le


theorem uniform_standardized_quantile_fractional_rate
    {γ M : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => |x| ^ (2 + γ)) ν →
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      (∫ x : ℝ, |x| ^ (2 + γ) ∂ν) ≤ M →
      ∀ n > (0 : ℕ),
        (∫ u, (cdfQuantile (normalizedConvolutionLaw ν n) u - cdfQuantile (gaussianReal 0 1) u) ^ 2
          ∂openUnitUniform) ≤ C * (n : ℝ) ^ (-γ / 256) := by
  obtain ⟨D, hD, hCDF⟩ := uniform_standardized_convolution_cdf_fractional_rate hγ hγ₁ hM
  obtain ⟨C, hC, hTransport⟩ := uniform_quantile_rate_of_cdf_rate hγ hD
  refine ⟨C, hC, ?_⟩
  intro ν _ hMoment hMean hSecond hBound n hn
  exact hTransport ν hMean hSecond (hCDF ν hMoment hMean hSecond hBound) n hn

end KacFiniteMomentLimitSet
