import KacLimitSet2611.ExponentialCoefficientLaw
import Mathlib.Probability.Moments.Basic

/-! Exponentially integrable coefficients have tilted polynomial
moments and a quadratic moment generating function near zero. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

theorem integrable_abs_pow_mul_exp_of_abs_exp {ν : Measure ℝ} {α β : ℝ}
    (h : Integrable (fun x : ℝ => Real.exp (α*|x|)) ν) (hβα : β<α) (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k*Real.exp (β*|x|)) ν := by
  let r := α-β
  let A := ((k.factorial:ℝ)/r^k)
  have hr : 0<r := sub_pos.mpr hβα
  have hk : 0<(k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hA : 0≤A := div_nonneg hk.le (pow_nonneg hr.le _)
  refine (h.const_mul A).mono' (by fun_prop) (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) _) (Real.exp_pos _).le)]
  calc
    _ = A*((r*|x|)^k/(k.factorial:ℝ))*Real.exp (β*|x|) := by
      unfold A
      rw [mul_pow]
      field_simp
    _ ≤ A*Real.exp (r*|x|)*Real.exp (β*|x|) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp (r*|x|) (mul_nonneg hr.le (abs_nonneg x)) k) hA)
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc,←Real.exp_add,show r*|x|+β*|x|=α*|x| by unfold r; ring]

private theorem exp_le_one_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1+x+x^2*Real.exp |x| := by
  have hc := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 2
  have hs : (∑ j ∈ Finset.range 2, (x:ℂ)^j/(j.factorial:ℂ)) = 1+(x:ℂ) := by
    norm_num [Finset.sum_range_succ]
  rw [hs,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at hc
  have h : |Real.exp x-(1+x)| ≤ x^2*Real.exp |x| := hc
  linarith only [(le_abs_self _).trans h]

theorem exists_coefficient_local_quadratic_mgf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x : ℝ, x ∂ν)=0) :
    ∃ A > (0:ℝ), ∃ a > (0:ℝ), ∀ t : ℝ, |t| ≤ a →
      Integrable (fun x : ℝ => Real.exp (t*x)) ν ∧
      (∫ x : ℝ, Real.exp (t*x) ∂ν) ≤ Real.exp (A*t^2) := by
  obtain ⟨α,hα,h⟩ := hExp
  let a := α/2
  let J (x : ℝ) := |x|^2*Real.exp (a*|x|)
  let C := ∫ x, J x ∂ν
  let A := C+1
  have ha : 0<a := by unfold a; linarith
  have hαa : a<α := by unfold a; linarith
  have hJ : Integrable J ν := integrable_abs_pow_mul_exp_of_abs_exp h hαa 2
  have hC : 0≤C := integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hA : 0<A := by unfold A; linarith
  have hI : Integrable (fun x : ℝ => x) ν := by
    simpa only [pow_one] using hasAbsoluteExponentialMoment_integrable_pow ⟨α,hα,h⟩ 1
  refine ⟨A,hA,a,ha,?_⟩
  intro t ht
  have htI := integrable_exp_mul_of_abs_exp h (ht.trans hαa.le)
  refine ⟨htI,?_⟩
  have hbound (x : ℝ) : Real.exp (t*x) ≤ (1+t*x)+t^2*J x := by
    have he := exp_le_one_add_sq_mul_exp_abs (t*x)
    apply he.trans
    have hex : Real.exp |t*x| ≤ Real.exp (a*|x|) := by
      rw [abs_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
    have hh : (t*x)^2 = t^2*|x|^2 := by rw [mul_pow,sq_abs]
    unfold J
    rw [hh,mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hex (sq_nonneg (|x|))) (sq_nonneg t)) _
  calc
    _ ≤ ∫ x : ℝ, (1+t*x)+t^2*J x ∂ν :=
      integral_mono htI (((integrable_const 1).add (hI.const_mul t)).add (hJ.const_mul _)) hbound
    _ = 1+t^2*C := by
      have h₁ : Integrable (fun x : ℝ => 1+t*x) ν := (integrable_const 1).add (hI.const_mul t)
      rw [integral_add h₁ (hJ.const_mul _), integral_add (integrable_const 1) (hI.const_mul t),
        integral_const,integral_const_mul,integral_const_mul,hmean]
      simp [C]
    _ ≤ 1+A*t^2 := by unfold A; nlinarith only [sq_nonneg t]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (A*t^2)]

theorem exists_coefficient_exponential_thirdMoment_parameter {ν : Measure ℝ}
    (hExp : HasAbsoluteExponentialMoment ν) :
    ∃ a > (0:ℝ), Integrable (fun x : ℝ => |x|^3*Real.exp (a*|x|)) ν ∧
      a*(∫ x : ℝ, |x|^3*Real.exp (a*|x|) ∂ν) ≤ 1 := by
  obtain ⟨α,hα,h⟩ := hExp
  let β := α/2
  let J (x : ℝ) := |x|^3*Real.exp (β*|x|)
  let C := ∫ x, J x ∂ν
  let a := min β (1/(C+1))
  have hβ : 0<β := by unfold β; linarith
  have hJ : Integrable J ν := integrable_abs_pow_mul_exp_of_abs_exp h (by unfold β; linarith) 3
  have hC : 0≤C := integral_nonneg (fun x => mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
  have hD : 0<C+1 := by linarith
  have ha : 0<a := lt_min hβ (one_div_pos.mpr hD)
  have hI : Integrable (fun x : ℝ => |x|^3*Real.exp (a*|x|)) ν :=
    integrable_abs_pow_mul_exp_of_abs_exp h ((min_le_left _ _).trans_lt (by unfold β; linarith)) 3
  have hle : (∫ x : ℝ, |x|^3*Real.exp (a*|x|) ∂ν) ≤ C := by
    apply integral_mono hI hJ
    intro x
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  refine ⟨a,ha,hI,?_⟩
  calc
    _ ≤ a*C := mul_le_mul_of_nonneg_left hle ha.le
    _ ≤ (1/(C+1))*C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
    _ ≤ _ := by rw [one_div,mul_comm,←div_eq_mul_inv,div_le_one hD]; linarith

end KacLimitSet2611

