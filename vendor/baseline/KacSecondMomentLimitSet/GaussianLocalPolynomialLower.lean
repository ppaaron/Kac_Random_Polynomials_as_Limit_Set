import KacSecondMomentLimitSet.SignGridRootLower
import KacLimitSet2611.GaussianZeroSeriesBridge
import KacLimitSet2611.GaussianSignGrid

set_option autoImplicit false

open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem gaussian_local_polynomial_lower_ae {a b : ℝ} (hab : a < b) :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ᶠ n : ℕ in atTop,
      gaussianIntervalZeroCount a b sample ≤
        realRootCount (kacPolynomial sample n) (Icc (Real.tanh a) (Real.tanh b)) := by
  filter_upwards [gaussianPowerSeries_absolute_ae, gaussianRegularProcess_powerSeries_ae,
    gaussianGridSignCount_eventually_eq_ae hab] with sample hAbsolute hRep hGrid
  obtain ⟨m, hm⟩ := hGrid.exists
  let x (j : ℕ) := Real.tanh (gaussianGridPoint a b m j)
  have hPoint (t : ℝ) : Tendsto (fun n : ℕ => (kacPolynomial sample n).eval (Real.tanh t)) atTop
      (𝓝 (gaussianPowerSeries sample (Real.tanh t))) := by
    have hTan : |Real.tanh t| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩
    have hSum := (hAbsolute (Real.tanh t) hTan).of_norm.hasSum.tendsto_sum_nat
    simpa only [Function.comp_apply, kacPolynomial_eval, kacEval] using hSum.comp (tendsto_add_atTop_nat 1)
  have hFlip (j : Fin (m + 1)) : ∀ᶠ n : ℕ in atTop,
      (if gaussianRegularProcess (gaussianGridPoint a b m j.val) sample *
          gaussianRegularProcess (gaussianGridPoint a b m (j.val + 1)) sample < 0 then (1 : ℕ) else 0) ≤
        (if (kacPolynomial sample n).eval (x j.val) * (kacPolynomial sample n).eval (x (j.val + 1)) < 0 then 1 else 0) := by
    by_cases hNeg : gaussianRegularProcess (gaussianGridPoint a b m j.val) sample *
        gaussianRegularProcess (gaussianGridPoint a b m (j.val + 1)) sample < 0
    · have hLimitNeg : gaussianPowerSeries sample (x j.val) * gaussianPowerSeries sample (x (j.val + 1)) < 0 := by
        rw [hRep, hRep] at hNeg
        have hFactor : 0 < (Real.cosh (gaussianGridPoint a b m j.val))⁻¹ *
            (Real.cosh (gaussianGridPoint a b m (j.val + 1)))⁻¹ := mul_pos (inv_pos.mpr (Real.cosh_pos _)) (inv_pos.mpr (Real.cosh_pos _))
        have hProduct : ((Real.cosh (gaussianGridPoint a b m j.val))⁻¹ *
              (Real.cosh (gaussianGridPoint a b m (j.val + 1)))⁻¹) *
            (gaussianPowerSeries sample (x j.val) * gaussianPowerSeries sample (x (j.val + 1))) < 0 := by
          convert hNeg using 1 <;> dsimp only [x] <;> ring
        exact (mul_neg_iff.mp hProduct).resolve_right (fun h => (not_lt_of_ge hFactor.le h.1).elim) |>.2
      have hLimit := (hPoint (gaussianGridPoint a b m j.val)).mul (hPoint (gaussianGridPoint a b m (j.val + 1)))
      filter_upwards [hLimit.eventually (eventually_lt_nhds hLimitNeg)] with n hn
      simp only [if_pos hNeg, x, if_pos hn, le_refl]
    · exact Eventually.of_forall (fun _ => by simp only [if_neg hNeg]; exact Nat.zero_le _)
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (m + 1),
      (if gaussianRegularProcess (gaussianGridPoint a b m j.val) sample *
          gaussianRegularProcess (gaussianGridPoint a b m (j.val + 1)) sample < 0 then (1 : ℕ) else 0) ≤
        (if (kacPolynomial sample n).eval (x j.val) * (kacPolynomial sample n).eval (x (j.val + 1)) < 0 then 1 else 0) := by
    simpa only [Finset.mem_univ, true_implies] using (Finset.eventually_all univ).mpr (fun j _ => hFlip j)
  filter_upwards [hAll] with n hn
  rw [← hm, gaussianGridSignCount]
  have hSum : (∑ j ∈ range (m + 1), if gaussianRegularProcess (gaussianGridPoint a b m j) sample *
      gaussianRegularProcess (gaussianGridPoint a b m (j + 1)) sample < 0 then (1 : ℕ) else 0) ≤
      ∑ j ∈ range (m + 1), if (kacPolynomial sample n).eval (x j) *
        (kacPolynomial sample n).eval (x (j + 1)) < 0 then 1 else 0 :=
    Finset.sum_le_sum (fun j hj => hn ⟨j, mem_range.mp hj⟩)
  apply hSum.trans
  have hRoots := realRootCount_ge_strict_sign_grid (kacPolynomial sample n) x
    (real_tanh_strictMono.monotone.comp (gaussianGridPoint_mono hab.le m)) (m + 1)
  simpa only [x, gaussianGridPoint_zero, gaussianGridPoint_last] using hRoots

end KacSecondMomentLimitSet
