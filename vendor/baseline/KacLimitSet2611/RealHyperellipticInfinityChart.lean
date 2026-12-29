import KacLimitSet2611.RealAffineCurveFibers
import Mathlib.Algebra.Polynomial.Reverse

/-! The ordinary chart at infinity uses the reciprocal variable and
even weighted degree. The algebraic transition and real infinity
fiber are explicit. -/
open Polynomial Set

namespace KacLimitSet2611

noncomputable def realHyperellipticInfinityPolynomial (p : ℝ[X]) : ℝ[X] :=
  X^(p.natDegree%2)*p.reverse

theorem realHyperellipticInfinityPolynomial_eval_inv {p : ℝ[X]} {x : ℝ} (hx : x≠0) :
    (realHyperellipticInfinityPolynomial p).eval x⁻¹ =
      p.eval x/x^(p.natDegree+p.natDegree%2) := by
  letI : Invertible x := invertibleOfNonzero hx
  have h := eval₂_reverse_mul_pow (RingHom.id ℝ) x p
  rw [eval₂_id,eval₂_id,invOf_eq_inv] at h
  have hr : p.reverse.eval x⁻¹=p.eval x/x^p.natDegree :=
    (eq_div_iff (pow_ne_zero _ hx)).mpr h
  rw [realHyperellipticInfinityPolynomial,eval_mul,eval_pow,eval_X,hr,inv_pow,pow_add]
  field_simp [pow_ne_zero _ hx]

theorem realHyperellipticInfinity_transition {p : ℝ[X]} {x y : ℝ} (hx : x≠0) :
    (y/x^((p.natDegree+1)/2))^2 = (realHyperellipticInfinityPolynomial p).eval x⁻¹ ↔
      y^2=p.eval x := by
  have hD : (p.natDegree+1)/2*2=p.natDegree+p.natDegree%2 := by omega
  rw [realHyperellipticInfinityPolynomial_eval_inv hx,div_pow,←pow_mul,hD,
    div_left_inj' (pow_ne_zero _ hx)]

theorem realHyperellipticInfinity_eval_zero_of_even (p : ℝ[X])
    (h : p.natDegree%2=0) :
    (realHyperellipticInfinityPolynomial p).eval 0=p.leadingCoeff := by
  simp [realHyperellipticInfinityPolynomial,h,←coeff_zero_eq_eval_zero]

theorem realHyperellipticInfinity_simple_branch_at_zero_of_odd (p : ℝ[X])
    (h : p.natDegree%2=1) :
    (realHyperellipticInfinityPolynomial p).eval 0=0 ∧
      (realHyperellipticInfinityPolynomial p).derivative.eval 0=p.leadingCoeff := by
  rw [realHyperellipticInfinityPolynomial,h,pow_one,derivative_mul]
  simp [eval_mul,eval_add,←coeff_zero_eq_eval_zero]

theorem realHyperellipticInfinity_fiber_ncard_le_two (p : ℝ[X]) :
    {y : ℝ | y^2=(realHyperellipticInfinityPolynomial p).eval 0}.ncard≤2 := by
  let d := (realHyperellipticInfinityPolynomial p).eval 0
  by_cases hd : d<0
  · have he : {y : ℝ | y^2=d}=∅ := by
      ext y
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro h
      linarith only [h,hd,sq_nonneg y]
    change {y : ℝ | y^2=d}.ncard≤2
    rw [he,ncard_empty]
    norm_num
  · let a := Real.sqrt d
    have hq : a^2=d := Real.sq_sqrt (le_of_not_gt hd)
    have he : {y : ℝ | y^2=d} = {a,-a} := by
      ext y
      simp only [mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
      rw [←hq]
      constructor
      · intro h
        have hm : (y-a)*(y+a)=0 := by nlinarith only [h]
        rcases mul_eq_zero.mp hm with he | he
        · exact Or.inl (sub_eq_zero.mp he)
        · exact Or.inr (eq_neg_of_add_eq_zero_left he)
      · rintro (rfl | rfl)
        · rfl
        · rw [neg_sq]
    change {y : ℝ | y^2=d}.ncard≤2
    rw [he]
    by_cases h : a=-a
    · rw [←h,pair_eq_singleton,ncard_singleton]
      norm_num
    · rw [ncard_pair h]

end KacLimitSet2611
