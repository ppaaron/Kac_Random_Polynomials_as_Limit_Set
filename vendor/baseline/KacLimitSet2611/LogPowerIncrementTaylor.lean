import KacLimitSet2611.LogPowerIncrement
import KacLimitSet2611.MomentTaylorOnInterval

/-! Taylor control of the radial increment, uniform over the negative-power weight. -/
open Set

namespace KacLimitSet2611

private noncomputable def logPowerThirdBound (a : ℝ) : ℝ :=
  2*(1/2:ℝ)^(-3:ℝ)+a*(a+1)*(a+2)*(1/2:ℝ)^(-a-3)

private theorem logPowerThirdBound_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ logPowerThirdBound a := by
  unfold logPowerThirdBound
  positivity

private theorem abs_iteratedDeriv_three_logPowerIncrement_le {a c x : ℝ}
    (ha : 0 ≤ a) (hc : c ∈ Icc (0:ℝ) 1) (hx : 1/2 ≤ x) :
    |iteratedDeriv 3 (logPowerIncrement a c) x| ≤ logPowerThirdBound a := by
  have hx0 : 0 < x := by linarith
  have hc0 := hc.1
  rw [iteratedDeriv_three_logPowerIncrement a c hx0, abs_of_nonneg (by positivity)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)) (by norm_num)
  · have hfac : c*a*(a+1)*(a+2) ≤ a*(a+1)*(a+2) := by
      calc
        c*a*(a+1)*(a+2) = c*(a*(a+1)*(a+2)) := by ring
        _ ≤ 1*(a*(a+1)*(a+2)) := mul_le_mul_of_nonneg_right hc.2 (by positivity)
        _ = a*(a+1)*(a+2) := one_mul _
    exact mul_le_mul hfac (Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith))
      (Real.rpow_nonneg hx0.le _) (by positivity)

private theorem logPowerIncrement_le_quadratic_on_half {a c h : ℝ} (ha : 0 ≤ a)
    (hc : c ∈ Icc (0:ℝ) 1) (hh : |h| ≤ 1/2) :
    logPowerIncrement a c (1+h) ≤
      (1+c*a)*h-(1+c*a*(a+1))/2*h^2+logPowerThirdBound a*|h|^3/6 := by
  have hseg : ∀ x ∈ uIcc (1:ℝ) (1+h), 1/2 ≤ x := by
    intro x hx
    have hh' := (abs_le.mp hh).1
    exact (le_min (by norm_num) (by linarith)).trans hx.1
  have H := abs_sub_momentTaylorTwo_le_on_segment (z:=1) (x:=h) (M:=logPowerThirdBound a)
    (fun x hx => contDiffAt_logPowerIncrement a c (by linarith [hseg x hx]))
    (fun x hx => abs_iteratedDeriv_three_logPowerIncrement_le ha hc (hseg x hx))
  have hval : logPowerIncrement a c 1 = 0 := by simp [logPowerIncrement]
  have hD1 := iteratedDeriv_one_logPowerIncrement a c (x:=1) (by norm_num)
  have hD2 := iteratedDeriv_two_logPowerIncrement a c (x:=1) (by norm_num)
  simp only [Real.one_rpow] at hD1 hD2
  have hPoly : momentTaylorTwo (logPowerIncrement a c) 1 h =
      (1+c*a)*h-(1+c*a*(a+1))/2*h^2 := by
    rw [momentTaylorTwo,hval,hD1,hD2]
    ring
  rw [hPoly] at H
  linarith [(abs_le.mp H).2]

/-- A second-order bound in a centered linear displacement and a quadratic
displacement, with a remainder requiring only a moment of order 2+γ. -/
theorem logPowerIncrement_le_quadratic {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c t A : ℝ, c ∈ Icc (0:ℝ) 1 → 0 ≤ t → |A| ≤ 2*t →
      0 < 1+A+t^2 →
      logPowerIncrement a c (1+A+t^2) ≤
        (1+c*a)*(A+t^2)-(1+c*a*(a+1))/2*A^2+C*t^(2+γ) := by
  let K : ℝ := 1+a*(a+1)
  let M : ℝ := logPowerThirdBound a
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := logPowerThirdBound_nonneg ha
  refine ⟨27*M/6+16*K, by positivity, ?_⟩
  intro c t A hc ht hA hx
  have hc0 := hc.1
  have hB : 0 ≤ (1+c*a*(a+1))/2 := by positivity
  have hBK : (1+c*a*(a+1))/2 ≤ K/2 := by
    have h := mul_le_mul_of_nonneg_right hc.2
      (show 0 ≤ a*(a+1) by positivity)
    dsimp [K]
    linarith only [h]
  by_cases hsmall : t ≤ 1/8
  · have ht1 : t ≤ 1 := by linarith
    have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    have hh : |A+t^2| ≤ 3*t := calc
      |A+t^2| ≤ |A|+|t^2| := abs_add_le _ _
      _ ≤ 3*t := by rw [abs_of_nonneg (sq_nonneg t)]; linarith
    have hTaylor := logPowerIncrement_le_quadratic_on_half ha hc
      (hh.trans (show 3*t ≤ 1/2 by linarith))
    rw [show 1+(A+t^2) = 1+A+t^2 by ring] at hTaylor
    have hCube : |A+t^2|^3 ≤ 27*t^3 := calc
      _ ≤ (3*t)^3 := pow_le_pow_left₀ (abs_nonneg _) hh _
      _ = _ := by ring
    have hErr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCube hM)
      (by norm_num : 0 ≤ (6:ℝ))
    have hSq : A^2-(A+t^2)^2 ≤ 4*t^3 := by
      have h := mul_le_mul_of_nonneg_right (abs_le.mp hA).1 (sq_nonneg t)
      nlinarith only [h,sq_nonneg (t^2)]
    have hQ := mul_le_mul_of_nonneg_left hSq hB
    have hQK := mul_le_mul_of_nonneg_right hBK (show 0 ≤ 4*t^3 by positivity)
    have htPow : t^3 ≤ t^(2+γ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by positivity) (by norm_num; linarith)
    have hR := mul_le_mul_of_nonneg_left htPow (show 0 ≤ 27*M/6+16*K by positivity)
    have hBudget := mul_nonneg hK (show 0 ≤ t^3 by positivity)
    dsimp [M] at hErr hR
    nlinarith only [hTaylor,hErr,hQ,hQK,hR,hBudget]
  · have ht8 : 1/8 ≤ t := (lt_of_not_ge hsmall).le
    have hlin := logPowerIncrement_le_linear ha hc0 hx
    have htγ : 1/8 ≤ t^γ := calc
      (1/8:ℝ) = (1/8:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (1/8:ℝ)^γ := Real.rpow_le_rpow_of_exponent_ge
        (x:=1/8) (by norm_num) (by norm_num) hγ₁
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) ht8 hγ.le
    have hPow : t^2 ≤ 8*t^(2+γ) := by
      have h := mul_le_mul_of_nonneg_left htγ (sq_nonneg t)
      rw [Real.rpow_add (by linarith : 0 < t),Real.rpow_two]
      nlinarith only [h]
    have hSq : A^2 ≤ 4*t^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg A) hA 2
      rw [sq_abs] at h
      nlinarith only [h]
    have hQ := mul_le_mul_of_nonneg_left hSq hB
    have hQK := mul_le_mul_of_nonneg_right hBK (show 0 ≤ 4*t^2 by positivity)
    have hBudget := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 2*K by positivity)
    have hExtra := mul_nonneg hM (Real.rpow_nonneg ht (2+γ))
    nlinarith only [hlin,hQ,hQK,hBudget,hExtra]

end KacLimitSet2611

