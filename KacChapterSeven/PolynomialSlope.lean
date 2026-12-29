import KacChapterSeven.SquareInterpolation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

theorem polynomial_endpoint_slope {d : ℕ} (hd : 0 < d) {P : ℝ[X]} (hp : P.natDegree ≤ d)
    {B h x : ℝ} (hh : 0 < h) (hv : ∀ t ∈ Icc x (x+h), |P.eval t| ≤ B) :
    |(derivative P).eval x| * h ≤ 4*(d:ℝ)^3 * B := by
  let c := h / (d:ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  have he : c * (d:ℝ)^2 = h := div_mul_cancel₀ _ (by positivity)
  let Q := P.comp (C c*X+C x)
  have hq : Q.natDegree ≤ d := by
    unfold Q
    rw [natDegree_comp]
    have hr : (C c * X + C x).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans_eq natDegree_X) (by simp))
    simpa using Nat.mul_le_mul hp hr
  have hz : ∀ t ∈ Icc (0:ℝ) ((d:ℝ)^2), |Q.eval t| ≤ B := by
    intro t ht
    unfold Q
    rw [eval_comp,eval_add,eval_mul,eval_X,eval_C,eval_C]
    exact hv _ ⟨le_add_of_nonneg_left (mul_nonneg hc.le ht.1),
      by linarith [mul_le_mul_of_nonneg_left ht.2 hc.le]⟩
  have hb := square_derivative hq hz
  unfold Q at hb
  simp only [derivative_comp,derivative_add,derivative_C_mul,derivative_X,derivative_C,
    mul_one,add_zero,eval_mul,eval_C,eval_comp,eval_add,eval_X,mul_zero,zero_add,
    abs_mul,abs_of_pos hc] at hb
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (d:ℝ)),
    congrArg (fun t => |(derivative P).eval x| * t) he]

theorem polynomial_near_value {d : ℕ} (hd : 0 < d) {P : ℝ[X]} (hp : P.natDegree ≤ d)
    {B h x : ℝ} (hh : 0 < h) (hv : ∀ t ∈ Icc x (x+2*h), |P.eval t| ≤ B)
    {y : ℝ} (hy : y ∈ Icc x (x+h)) :
    |P.eval y - P.eval x| * h ≤ 4*(d:ℝ)^3 * B * (y-x) := by
  rcases hy.1.eq_or_lt with he|hl
  · rw [he,sub_self,abs_zero,zero_mul,sub_self,mul_zero]
  obtain ⟨t,ht,hb⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => (derivative P).eval t) hl P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hu := polynomial_endpoint_slope hd hp hh (x:=t) (B:=B) (by
    intro u hu
    exact hv _ ⟨by linarith [hu.1,ht.1],by linarith [hu.2,ht.2,hy.2]⟩)
  rw [hb,abs_div,abs_of_pos (sub_pos.mpr hl),div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hl)] at hu
  exact hu

end KacChapterSeven
