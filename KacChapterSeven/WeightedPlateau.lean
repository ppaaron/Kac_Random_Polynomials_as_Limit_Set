import KacChapterSeven.WeightedMaximum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

theorem weighted_plateau {r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : P.natDegree ≤ r)
    {L s W x y δ : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (he : polyEnvelope P L s x = W) (hu : ∀ t, 0 ≤ t → polyEnvelope P L s t ≤ W)
    (hδ : 32*(r:ℝ)^3*Real.exp s*L*δ ≤ 1) (hy : y ∈ Icc x (x+δ)) :
    W / 2 ≤ polyEnvelope P L s y := by
  have hδ0 : 0 ≤ δ := by linarith [hy.1,hy.2]
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr3 : 1 ≤ (r:ℝ)^3 := one_le_pow₀ hr1
  have hs1 : s+1 ≤ Real.exp s := Real.add_one_le_exp _
  have hb : 32*(s+1)*(L*δ) ≤ 1 := by
    refine le_trans ?_ hδ
    rw [mul_assoc _ L]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hr3 (Real.exp_pos s).le]) (by positivity)
  have hl : δ ≤ 1/(2*L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs (show 0 ≤ L*δ by positivity)]
  have hconv (t : ℝ) (ht : t ∈ Icc x (x+2*(1/(2*L)))) :
      |P.eval t| ≤ |P.eval x| *Real.exp s := by
    have ha := polyEnvelope_bound.mp (hu t (hx.trans ht.1))
    rw [←he,polyEnvelope,mul_assoc,←Real.exp_add] at ha
    have ht' : L*t ≤ L*x+1 := by
      have h := mul_le_mul_of_nonneg_left ht.2 hL.le
      convert h using 1
      field_simp
    exact ha.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left ht' hs])) (abs_nonneg _))
  have ha := polynomial_near_value hr hp (by positivity) hconv
    ⟨hy.1,by linarith [hy.2]⟩
  have ha' : |P.eval y - P.eval x| * 4 ≤ |P.eval x| := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at ha
    have hm := mul_le_mul_of_nonneg_left (show y-x ≤ δ by linarith [hy.2])
      (show 0 ≤ 32*(r:ℝ)^3*Real.exp s*L by positivity)
    linarith only [ha,mul_le_mul_of_nonneg_left (hm.trans hδ) (abs_nonneg (P.eval x))]
  have hab := abs_sub_abs_le_abs_sub (P.eval x) (P.eval y)
  rw [abs_sub_comm (P.eval x)] at hab
  have hg : 3*|P.eval x| ≤ 4*|P.eval y| := by linarith only [hab,ha']
  have hj : 3/4 ≤ Real.exp (-(L*s*y) - -(L*s*x)) := by
    have hh := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hL.le hs)
    linarith only [Real.add_one_le_exp (-(L*s*y) - -(L*s*x)),hb,hh,
      mul_nonneg hL.le hδ0]
  rw [←he,polyEnvelope,polyEnvelope,show -(L*s*y) = (-(L*s*y) - -(L*s*x)) + -(L*s*x) by ring,
    Real.exp_add,←mul_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hg,mul_le_mul_of_nonneg_left hj (abs_nonneg (P.eval y)),abs_nonneg (P.eval y)]) (Real.exp_pos _).le

end KacChapterSeven
