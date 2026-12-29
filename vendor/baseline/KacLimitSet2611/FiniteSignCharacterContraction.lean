import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! The characteristic function of a symmetric sign has a quantitative
gap on every nontrivial odd-order character. -/
open Finset

namespace KacLimitSet2611

noncomputable def signCharacterAverage {A : Type*} [AddCommGroup A]
    (χ : AddChar A ℂ) (x : A) : ℂ :=
  (χ x+χ (-x))/2

theorem norm_signCharacterAverage_le_one {A : Type*} [AddCommGroup A] [Finite A]
    (χ : AddChar A ℂ) (x : A) :
    ‖signCharacterAverage χ x‖ ≤ 1 := by
  rw [signCharacterAverage,norm_div,Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    have h := norm_add_le (χ x) (χ (-x))
    rw [χ.norm_apply,χ.norm_apply] at h
    linarith only [h])

private theorem norm_one_sub_pow_le_of_norm_one {z : ℂ} (hz : ‖z‖=1) (k : ℕ) :
    ‖1-z^k‖ ≤ k*‖1-z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (1:ℂ)-z^(k+1)=(1-z^k)+z^k*(1-z) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖1-z^k‖+‖z^k*(1-z)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul,norm_pow,hz,one_pow,one_mul,Nat.cast_succ]; nlinarith only [ih]

theorem inv_le_norm_one_sub_of_pow_eq_one {q : ℕ} (hq : 0<q) {z : ℂ}
    (hz : ‖z‖=1) (hp : z^q=1) (hne : z≠1) :
    (q:ℝ)⁻¹ ≤ ‖1-z‖ := by
  have h := geom_sum_mul z q
  rw [hp,sub_self] at h
  have hs : ∑ k ∈ range q, z^k=0 := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hnorm : ‖∑ k ∈ range q, ((1:ℂ)-z^k)‖=q := by
    rw [sum_sub_distrib,hs,sub_zero]
    simp
  have hb : (q:ℝ) ≤ (q:ℝ)^2*‖1-z‖ := calc
    _ = ‖∑ k ∈ range q, ((1:ℂ)-z^k)‖ := hnorm.symm
    _ ≤ ∑ k ∈ range q, ‖(1:ℂ)-z^k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range q, (q:ℝ)*‖1-z‖ :=
      sum_le_sum (fun k hk => (norm_one_sub_pow_le_of_norm_one hz k).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hk).le) (norm_nonneg _)))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,pow_two]; ring
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hq').mpr
  exact (mul_le_mul_iff_right₀ hq').mp (by nlinarith only [hb])

theorem norm_signCharacterAverage_le_exp {A : Type*} [AddCommGroup A] [Finite A]
    (χ : AddChar A ℂ) (x : A) :
    ‖signCharacterAverage χ x‖ ≤ Real.exp (-(‖1-χ (x+x)‖^2)/8) := by
  let u := ‖signCharacterAverage χ x‖
  let v := ‖1-χ (x+x)‖
  have hu : u≤1 := norm_signCharacterAverage_le_one χ x
  have hDiff : ‖χ x-χ (-x)‖=v := by
    have hm : ‖(χ x-χ (-x))*χ x‖=‖χ x-χ (-x)‖ := by rw [norm_mul,χ.norm_apply,mul_one]
    have hX : χ (-x)*χ x=1 := by rw [←χ.map_add_eq_mul,neg_add_cancel,χ.map_zero_eq_one]
    rw [sub_mul,hX,←χ.map_add_eq_mul,norm_sub_rev] at hm
    exact hm.symm
  have hSum : ‖χ x+χ (-x)‖=2*u := by
    simp only [u,signCharacterAverage,norm_div,Complex.norm_ofNat]
    ring
  have hPar := parallelogram_law_with_norm ℝ (χ x) (χ (-x))
  rw [hDiff,hSum,χ.norm_apply,χ.norm_apply] at hPar
  have hS : v^2 ≤ 8*(1-u) := by nlinarith only [hPar,sq_nonneg (1-u)]
  exact (show u≤-(v^2)/8+1 by linarith only [hS]).trans (Real.add_one_le_exp _)

theorem norm_signCharacterAverage_le_exp_of_odd_exponent
    {A : Type*} [AddCommGroup A] [Finite A] {q : ℕ} (hq : Odd q)
    (χ : AddChar A ℂ) (x : A) (hExponent : q • x = 0) (hx : χ x≠1) :
    ‖signCharacterAverage χ x‖ ≤ Real.exp (-1/(8*(q:ℝ)^2)) := by
  have hq₀ : 0<q := hq.pos
  have hPow : χ x^q=1 := by rw [←χ.map_nsmul_eq_pow,hExponent,χ.map_zero_eq_one]
  have hTwo : χ (x+x)≠1 := by
    intro h
    have hs : χ x^2=1 := by rw [pow_two,←χ.map_add_eq_mul,h]
    obtain ⟨j,hj⟩ := hq
    rw [hj,pow_add,pow_mul,hs,one_pow,one_mul,pow_one] at hPow
    exact hx hPow
  have hp : χ (x+x)^q=1 := by rw [←χ.map_nsmul_eq_pow,nsmul_add,hExponent,zero_add,χ.map_zero_eq_one]
  have hV := inv_le_norm_one_sub_of_pow_eq_one hq₀ (χ.norm_apply _) hp hTwo
  refine (norm_signCharacterAverage_le_exp χ x).trans (Real.exp_le_exp.mpr ?_)
  have hV₂ := pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) q)) hV 2
  rw [inv_pow] at hV₂
  calc
    _ ≤ -((q:ℝ)^2)⁻¹ / 8 := div_le_div_of_nonneg_right (neg_le_neg hV₂) (by norm_num)
    _ = _ := by field_simp [Nat.cast_ne_zero.mpr hq₀.ne']

end KacLimitSet2611
