import Mathlib

/-! Cancellation of the block count and jet inverse scales in the
concentration bound. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem matrixSmallBallBase_le_of_inverse_scale
    {m : ℕ} {s r p ρ t R : ℝ} (hs : 0 < s) (hr : 0 < r) (hp : 0 < p)
    (hρ : 0 ≤ ρ) (ht : 0 < t) (hm : 1/4 ≤ t*(m:ℝ)) (hR : s⁻¹ ≤ R) :
    (20/(1-Real.exp (-(1/4:ℝ))))*(1+ρ/(s*r))/Real.sqrt ((m:ℝ)*p) ≤
      (40/((1-Real.exp (-(1/4:ℝ)))*Real.sqrt p))*
        (Real.sqrt t+Real.sqrt t*ρ*R/r) := by
  let C := 20/(1-Real.exp (-(1/4:ℝ)))
  have hC : 0 < C := by
    have h := Real.exp_lt_one_iff.mpr (by norm_num : -(1/4:ℝ)<0)
    exact div_pos (by norm_num) (sub_pos.mpr h)
  have hm₀ : 0 < (m:ℝ) := by
    by_contra! hf
    have hn := mul_nonpos_of_nonneg_of_nonpos ht.le hf
    linarith only [hm,hn]
  have hp' : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have ht' : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hm' : 0 < Real.sqrt ((m:ℝ)*p) := Real.sqrt_pos.mpr (mul_pos hm₀ hp)
  have hM : Real.sqrt p ≤ (2*Real.sqrt t)*Real.sqrt ((m:ℝ)*p) := by
    apply (sq_le_sq₀ hp'.le (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt ht.le,Real.sq_sqrt (mul_nonneg hm₀.le hp.le)]
    have h := mul_le_mul_of_nonneg_right hm hp.le
    nlinarith only [h]
  have hM' : (Real.sqrt ((m:ℝ)*p))⁻¹ ≤ (2*Real.sqrt t)/Real.sqrt p := by
    apply (le_div_iff₀ hp').mpr
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hm').mpr hM
  have hR₀ : 0 ≤ R := (inv_nonneg.mpr hs.le).trans hR
  have hN : ρ/(s*r) ≤ ρ*R/r := by
    rw [show ρ/(s*r)=ρ*s⁻¹/r by field_simp [hs.ne',hr.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hρ) hr.le
  change C*(1+ρ/(s*r))/Real.sqrt ((m:ℝ)*p) ≤ _
  calc
    _ ≤ (C*(1+ρ*R/r))*((2*Real.sqrt t)/Real.sqrt p) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hN 1) hC.le) hM'
        (inv_nonneg.mpr hm'.le) (by positivity)
    _ = _ := by
      unfold C
      have hden : 0 < 1-Real.exp (-(1/4:ℝ)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      field_simp [hden.ne',hp'.ne',hr.ne']
      ring

theorem sqrt_mul_radius_mul_inverse_scale {d : ℕ} {t h E η C γ : ℝ}
    (ht : 0 < t)
    (hD : (d:ℝ) ≤ η*h) (hE₀ : 0 ≤ E)
    (hE : E ≤ Real.sqrt (η*C)*h/Real.sqrt t*Real.exp (γ*h/2)) :
    Real.sqrt t*(Real.sqrt (d:ℝ)*Real.exp (-γ*h))*E ≤
      (Real.sqrt (η*h)*Real.sqrt (η*C))*h*Real.exp (-γ*h/2) := by
  have ht' := Real.sqrt_pos.mpr ht
  calc
    _ ≤ Real.sqrt t*(Real.sqrt (η*h)*Real.exp (-γ*h))*
      (Real.sqrt (η*C)*h/Real.sqrt t*Real.exp (γ*h/2)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hD)
          (Real.exp_pos _).le) ht'.le) hE hE₀ (by positivity)
    _ = _ := by
      calc
        _ = (Real.sqrt (η*h)*Real.sqrt (η*C))*h*(Real.exp (-γ*h)*Real.exp (γ*h/2)) := by
          field_simp [ht'.ne']
        _ = _ := by
          rw [←Real.exp_add]
          congr 1
          apply congrArg Real.exp
          ring

end KacLimitSet2611

