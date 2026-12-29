import KacChapterSeven.LayerWitness

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def translateRow (t : ℝ) (ξ : Path) (j : ℕ) := Real.exp (t*j) * ξ j

theorem translated_damping (P : Polynomial ℝ) (t x : ℝ) (i : ℕ) :
    dampedPolynomial P (x-t) i = dampedPolynomial P x i * Real.exp (t*i) := by
  rw [dampedPolynomial,dampedPolynomial,mul_assoc,←Real.exp_add]
  congr 2
  ring

variable {E F : Finset ℕ} {t : ℝ} {h q : ℕ}

theorem LayerKernel.translated_decay (hk : LayerKernel E F t h q) {x : ℝ} (hx : t ≤ x) (i : ℕ) (hi : t*i ≤ h/4) :
    √((i:ℝ)+1) * |dampedPolynomial (highPolynomial E F t h q) (x-t) i| ≤
      4*Real.exp (-(h:ℝ)/2-t*i/16) := by
  obtain ⟨R,ℓ,hR,hℓ,hs,hd,hsc⟩ := hk.budget
  rw [div_eq_mul_one_div (h:ℝ) 8,mul_comm (h:ℝ)] at hsc
  have hc : 7*t/8 ≤ (x:ℂ).re := by rw [Complex.ofReal_re]; linarith [hk.pos]
  have hv := filtered_high_kernel_radius_decay E F hk.pos hk.small hR hℓ hs hk.order hk.room
    hk.scale hd hsc i (x:ℂ) hc
  rw [highPolynomial_eval,Complex.norm_real,Real.norm_eq_abs] at hv
  rw [translated_damping, abs_mul,abs_of_pos (Real.exp_pos _),←mul_assoc]
  apply (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans
  have h' : 1/4 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    linarith [Real.exp_one_lt_d9]
  rw [mul_assoc _ (Real.exp (-t*i/4)) (Real.exp (t*i)),←Real.exp_add]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h' h)
      (by positivity : (0:ℝ) ≤ 2*Real.exp (1/8*↑h))) (Real.exp_pos _).le)
  rw [←Real.exp_nat_mul,mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add]
  exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr
    (by linarith only [hi,mul_nonneg hk.pos.le (Nat.cast_nonneg (α:=ℝ) i),Nat.cast_nonneg (α:=ℝ) h]))
    (Real.exp_pos _).le (by norm_num)

end KacChapterSeven
