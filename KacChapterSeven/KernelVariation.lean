import KacChapterSeven.LayerApproximation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

theorem decay_increment {t x h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    |Real.exp (-(t*(x+h)))-Real.exp (-(t*x))| ≤ Real.exp (-(t*x))*(t*h) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))),
    mul_add t,neg_add,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t*h)))
    (Real.exp_pos (-(t*x))).le]

variable {P : ℝ[X]} {L s W Y x u w : ℝ} {r e : ℕ}

theorem KernelBound.step_poly (hk : KernelBound P L s W Y r e) (hr : 0 < r)
    (hL : 30 ≤ L) (hs : 0 ≤ s) (hy : 0 ≤ Y) (hx : 0 ≤ x)
    (hw : L ≤ w) :
    |P.eval (x+1/w)-P.eval x| *Real.exp (-(L*s*x)) ≤
      4*(r:ℝ)^3*L*Real.exp (2*s)*(W*Real.exp (2-2*(x/(1+Y))))/w := by
  have hl : 0 < L := by linarith
  have hw' := hl.trans_le hw
  have hn := hk.nn
  let B := W*Real.exp (2-2*(x/(1+Y)))
  have ht (t : ℝ) (h : t ∈ Icc x (x+2*(1/L))) :
      |P.eval t| ≤ (B*Real.exp (2*s))*Real.exp (L*s*x) := by
    have hb := polyEnvelope_bound.mp (hk.tilt hL hy (hx.trans h.1))
    refine hb.trans ?_
    unfold B
    rw [mul_assoc _ (Real.exp (2*s)),←Real.exp_add,mul_assoc,←Real.exp_add,
      mul_assoc W,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hn
    rw [Real.exp_le_exp]
    have ha := mul_le_mul_of_nonneg_left h.2 (mul_nonneg hl.le hs)
    rw [mul_add,show L*s*(2*(1/L))=2*s by field_simp] at ha
    linarith only [ha,div_le_div_of_nonneg_right h.1 (show 0 ≤ 1+Y by positivity)]
  have he := polynomial_near_value hr hk.degree (show 0 < 1/L by positivity) ht
    (y:=x+1/w) ⟨le_add_of_nonneg_right (by positivity),
      add_le_add_right (one_div_le_one_div_of_le hl hw) _⟩
  rw [add_sub_cancel_left] at he
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hf := mul_le_mul_of_nonneg_right he hl.le
  rw [mul_assoc _ (1/L),div_mul_cancel₀ _ hl.ne',mul_one] at hf
  exact hf.trans_eq (by unfold B; ring)

theorem KernelBound.step (hk : KernelBound P L s W Y r e) (hr : 0 < r)
    (hL : 30 ≤ L) (hs : 0 ≤ s) (hy : 0 ≤ Y) (hx : 0 ≤ x)
    (hw : L ≤ w) :
    |kernelVal P L s (x+1/w)-kernelVal P L s x| ≤
      (4*(r:ℝ)^3*L*Real.exp (2*s)+L*s)*(W*Real.exp (2-2*(x/(1+Y))))/w := by
  have hl : 0 < L := by linarith
  have hw' := hl.trans_le hw
  have ht := mul_nonneg hl.le hs
  let E (t : ℝ) := Real.exp (-(L*s*t))
  have he : E (x+1/w) ≤ E x := Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ht))
  unfold kernelVal
  rw [show P.eval (x+1/w)*Real.exp (-(L*s*(x+1/w)))-P.eval x*Real.exp (-(L*s*x)) =
    (P.eval (x+1/w)-P.eval x)*E (x+1/w) + P.eval x*(E (x+1/w)-E x) by unfold E; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < E (x+1/w) from Real.exp_pos _),add_mul,add_div]
  refine add_le_add ((mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    (hk.step_poly hr hL hs hy hx hw)) ?_
  refine (mul_le_mul_of_nonneg_left (decay_increment (x:=x) ht
    (by positivity : 0 ≤ 1/w)) (abs_nonneg (P.eval x))).trans ?_
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hk.tilt hL hy hx)
    (by positivity : 0 ≤ L*s*(1/w))).trans_eq (by ring)

end KacChapterSeven
