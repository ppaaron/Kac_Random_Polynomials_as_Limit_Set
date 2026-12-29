import KacLimitSet2611.KacLocalExponentialMoments

/-! The local quadratic bound on the moment generating function retains
a positive power of a small second moment. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

private theorem exp_le_linear_add_remainder (x : ℝ) :
    Real.exp x ≤ 1 + x + x^2 * Real.exp |x| := by
  have hc := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 2
  have hs : (∑ j ∈ Finset.range 2, (x:ℂ)^j/(j.factorial:ℂ)) = 1+(x:ℂ) := by
    norm_num [Finset.sum_range_succ]
  rw [hs,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at hc
  have h : |Real.exp x-(1+x)| ≤ x^2*Real.exp |x| := hc
  linarith only [(le_abs_self _).trans h]

theorem local_exp_moment_bound_of_small_second
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a B V q t : ℝ}
    (ha : 0 < a) (hq : 0 < q)
    (hExp : Integrable (fun x => Real.exp (a*|x|)) μ)
    (hExpB : (∫ x,Real.exp (a*|x|) ∂μ) ≤ B)
    (hmean : (∫ x : ℝ,x ∂μ)=0)
    (hsecond : (∫ x : ℝ,x^2 ∂μ) ≤ V*q^2)
    (ht : |t| ≤ a/4) :
    Integrable (fun x => Real.exp (t*x)) μ ∧
      (∫ x,Real.exp (t*x) ∂μ) ≤ Real.exp (((V+(8/a^2)*B)/2)*q*t^2) := by
  let J (x : ℝ) := x^2*Real.exp ((a/4)*|x|)
  let H (x : ℝ) := x^2*Real.exp ((a/2)*|x|)
  let D := (V+(8/a^2)*B)/2
  have hpart (b : ℝ) (hb : b<a) :
      Integrable (fun x => x^2*Real.exp (b*|x|)) μ := by
    simpa only [sq_abs] using integrable_abs_pow_mul_exp_of_abs_exp hExp hb 2
  have hJ : Integrable J μ := hpart _ (by linarith)
  have hH : Integrable H μ := hpart _ (by linarith)
  have hp (k : ℕ) := hasAbsoluteExponentialMoment_integrable_pow ⟨a,ha,hExp⟩ k
  have hHmean : (∫ x,H x ∂μ) ≤ (8/a^2)*B := by
    calc
      _ ≤ ∫ x, (8/a^2)*Real.exp (a*|x|) ∂μ := by
        apply integral_mono hH (hExp.const_mul _)
        intro x
        let w := (a/2)*|x|
        have hw : 0≤w := by unfold w; positivity
        have h := Real.pow_div_factorial_le_exp w hw 2
        norm_num [Nat.factorial_succ] at h
        have hv : (a^2/8)*x^2 ≤ Real.exp w := by
          convert h using 1
          unfold w
          rw [mul_pow,sq_abs]
          ring
        have hX : x^2 ≤ (8/a^2)*Real.exp w := by
          have ha2 : 0 < a^2 := by positivity
          rw [div_mul_eq_mul_div,le_div_iff₀ ha2]
          nlinarith only [hv]
        have hY := mul_le_mul_of_nonneg_right hX (Real.exp_pos w).le
        change x^2*Real.exp w ≤ _
        refine hY.trans_eq ?_
        rw [mul_assoc,← Real.exp_add]
        congr 2
        unfold w
        ring
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hExpB (by positivity)
  have hYoung (x : ℝ) : J x ≤ (q⁻¹/2)*x^2+(q/2)*H x := by
    let u := Real.exp ((a/4)*|x|)
    have hu : u^2=Real.exp ((a/2)*|x|) := by
      unfold u
      rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*((a/4)*|x|)=(a/2)*|x| by push_cast; ring]
    have h := sq_nonneg (x-q*x*u)
    change x^2*u ≤ (q⁻¹/2)*x^2+(q/2)*(x^2*Real.exp ((a/2)*|x|))
    rw [←hu,← one_div]
    apply (le_of_mul_le_mul_left _ (show 0 < 2*q by positivity))
    calc
      (2*q)*(x^2*u) ≤ x^2+q^2*(x^2*u^2) := by nlinarith only [h]
      _ = (2*q)*(1/q/2*x^2+q/2*(x^2*u^2)) := by field_simp [hq.ne']
  have hJmean : (∫ x,J x ∂μ) ≤ D*q := by
    have hI : Integrable (fun x : ℝ => (q⁻¹/2)*x^2) μ := (hp 2).const_mul _
    have hO : Integrable (fun x => (q/2)*H x) μ := hH.const_mul _
    calc
      _ ≤ ∫ x, (q⁻¹/2)*x^2+(q/2)*H x ∂μ := integral_mono hJ (hI.add hO) hYoung
      _ = (q⁻¹/2)*(∫ x : ℝ,x^2 ∂μ)+(q/2)*(∫ x,H x ∂μ) := by
        rw [integral_add hI hO,integral_const_mul,integral_const_mul]
      _ ≤ (q⁻¹/2)*(V*q^2)+(q/2)*((8/a^2)*B) := add_le_add
        (mul_le_mul_of_nonneg_left hsecond (by positivity))
        (mul_le_mul_of_nonneg_left hHmean (by positivity))
      _ = _ := by unfold D; field_simp [hq.ne']
  have htI := integrable_exp_mul_of_abs_exp hExp (ht.trans (by linarith))
  refine ⟨htI,?_⟩
  have hXI : Integrable (fun x : ℝ => (1:ℝ)+t*x) μ :=
    (integrable_const _).add (by simpa only [pow_one] using (hp 1).const_mul t)
  have hTI : Integrable (fun x => t^2*J x) μ := hJ.const_mul _
  calc
    _ ≤ ∫ x, (1+t*x)+t^2*J x ∂μ := by
      apply integral_mono htI (hXI.add hTI)
      intro x
      apply (exp_le_linear_add_remainder (t*x)).trans
      change 1+t*x+(t*x)^2*Real.exp |t*x| ≤ 1+t*x+t^2*J x
      rw [abs_mul,mul_pow,mul_assoc (t^2)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ht (abs_nonneg _))) (sq_nonneg x)) (sq_nonneg t)) _
    _ = 1+t^2*(∫ x,J x ∂μ) := by
      have hI : Integrable (fun x : ℝ => t*x) μ := by simpa only [pow_one] using (hp 1).const_mul t
      rw [integral_add hXI hTI,integral_add (integrable_const (1:ℝ)) hI,
        integral_const,integral_const_mul,integral_const_mul,hmean]
      simp
    _ ≤ 1+t^2*(D*q) := by gcongr
    _ ≤ _ := by
      have := Real.add_one_le_exp (D*q*t^2)
      unfold D at *
      linarith only [this]

end KacLimitSet2611

