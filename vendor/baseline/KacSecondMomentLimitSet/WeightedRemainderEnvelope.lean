import KacSecondMomentLimitSet.KernelRemainderEnvelope

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem weighted_remainder_envelope_le {L h t : ℝ} (hL : 0 ≤ L) (hh : 1 ≤ h) (J : Finset ℕ) :
    h * Real.exp (h / 32) * highKernelRemainderEnvelope L J t h ≤
      (4 * L) * ∑ i ∈ J, h ^ 2 *
        Real.exp (-(h / 16) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|)) := by
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hCoef : 2 * L * h * (h + 1) ≤ 4 * L * h ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show h + 1 ≤ 2 * h by linarith only [hh])
      (show 0 ≤ 2 * L * h by positivity)
    nlinarith only [h]
  have hCoef0 : 0 ≤ 4 * L * h ^ 2 := by positivity
  have hTerm (i : ℕ) :
      (2 * L * h * (h + 1)) * (Real.exp (h / 32) *
        Real.exp (-(h / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|))) ≤
      (4 * L * h ^ 2) * Real.exp (-(h / 16) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|)) := by
    have hD : h ≤ h * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|) := by
      nlinarith only [mul_nonneg hh0 (abs_nonneg (Real.log (t * ((i : ℝ) + 1) / h)))]
    have hExp : Real.exp (h / 32) *
        Real.exp (-(h / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|)) ≤
      Real.exp (-(h / 16) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hD, hh0]
    exact mul_le_mul hCoef hExp (by positivity) hCoef0
  calc
    _ = ∑ i ∈ J, (2 * L * h * (h + 1)) * (Real.exp (h / 32) *
        Real.exp (-(h / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|))) := by
      dsimp only [highKernelRemainderEnvelope]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ ≤ ∑ i ∈ J, (4 * L * h ^ 2) *
        Real.exp (-(h / 16) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|)) :=
      Finset.sum_le_sum (fun i _ => hTerm i)
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _hi; ring

end KacSecondMomentLimitSet
