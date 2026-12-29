import Mathlib

set_option autoImplicit false

open MeasureTheory Finset

namespace KacFiniteMomentLimitSet

theorem finite_log_ratio_point_bound (m : ℕ) (f g : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≠ 0) :
    Real.exp ((∑ i : Fin m, Real.log (2 * (1 + f i) / |g i|)) / 8) ≤
      (2 : ℝ) ^ m * ((∏ i : Fin m, (1 + f i)) + ∏ i : Fin m, |g i| ^ (-(1 / 4 : ℝ))) := by
  let U : ℝ := ∑ i : Fin m, Real.log (1 + f i)
  let V : ℝ := ∑ i : Fin m, (-(1 / 4 : ℝ)) * Real.log |g i|
  have hU : 0 ≤ U := sum_nonneg (fun i _ => Real.log_nonneg (by linarith only [hf i]))
  have hLog (i : Fin m) : Real.log (2 * (1 + f i) / |g i|) =
      Real.log 2 + Real.log (1 + f i) - Real.log |g i| := by
    have hOne : 0 < 1 + f i := by linarith only [hf i]
    rw [Real.log_div (mul_ne_zero (by norm_num) hOne.ne') (abs_pos.mpr (hg i)).ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hOne.ne']
  have hSplit : (∑ i : Fin m, Real.log (2 * (1 + f i) / |g i|)) / 8 =
      (m : ℝ) * Real.log 2 / 8 + U / 8 + V / 2 := by
    simp_rw [hLog]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [U, V]
    rw [← mul_sum]
    ring
  have hUSquare : Real.exp (U / 2) ^ 2 = Real.exp U := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hVSquare : Real.exp (V / 2) ^ 2 = Real.exp V := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hYoung : Real.exp (U / 2) * Real.exp (V / 2) ≤ Real.exp U + Real.exp V := by
    nlinarith only [sq_nonneg (Real.exp (U / 2) - Real.exp (V / 2)), hUSquare, hVSquare,
      Real.exp_pos U, Real.exp_pos V]
  have hCore : Real.exp (U / 8 + V / 2) ≤ Real.exp U + Real.exp V := by
    calc
      _ ≤ Real.exp (U / 2 + V / 2) := Real.exp_le_exp.mpr (by linarith only [hU])
      _ = Real.exp (U / 2) * Real.exp (V / 2) := Real.exp_add _ _
      _ ≤ _ := hYoung
  have hTwo : Real.exp ((m : ℝ) * Real.log 2 / 8) ≤ (2 : ℝ) ^ m := by
    have hLogTwo : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    calc
      _ ≤ Real.exp ((m : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hLogTwo])
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hExpU : Real.exp U = ∏ i : Fin m, (1 + f i) := by
    dsimp only [U]
    rw [Real.exp_sum]
    apply prod_congr rfl
    intro i _
    exact Real.exp_log (by linarith only [hf i])
  have hExpV : Real.exp V = ∏ i : Fin m, |g i| ^ (-(1 / 4 : ℝ)) := by
    dsimp only [V]
    rw [Real.exp_sum]
    apply prod_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (abs_pos.mpr (hg i))]
    congr 1
    ring
  rw [hSplit, add_assoc, Real.exp_add]
  have h := mul_le_mul hTwo hCore (Real.exp_pos _).le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)
  simpa only [hExpU, hExpV] using h

theorem finite_log_ratio_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℕ) (f g : Fin m → Ω → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hf₀ : ∀ i sample, 0 ≤ f i sample) (hgNe : ∀ i, ∀ᵐ sample ∂μ, g i sample ≠ 0)
    (hA : Integrable (fun sample => ∏ i : Fin m, (1 + f i sample)) μ)
    (hB : Integrable (fun sample => ∏ i : Fin m, |g i sample| ^ (-(1 / 4 : ℝ))) μ) :
    Integrable (fun sample => Real.exp ((∑ i : Fin m, Real.log (2 * (1 + f i sample) / |g i sample|)) / 8)) μ ∧
    (∫ sample, Real.exp ((∑ i : Fin m, Real.log (2 * (1 + f i sample) / |g i sample|)) / 8) ∂μ) ≤
      (2 : ℝ) ^ m * ((∫ sample, ∏ i : Fin m, (1 + f i sample) ∂μ) +
        ∫ sample, ∏ i : Fin m, |g i sample| ^ (-(1 / 4 : ℝ)) ∂μ) := by
  have hLogMeas (i : Fin m) : AEMeasurable (fun sample => Real.log (2 * (1 + f i sample) / |g i sample|)) μ :=
    ((aemeasurable_const.mul (aemeasurable_const.add (hf i).aemeasurable)).div (hg i).aemeasurable.abs).log
  have hSumMeas : AEMeasurable (fun sample => ∑ i : Fin m, Real.log (2 * (1 + f i sample) / |g i sample|)) μ := by
    convert Finset.aemeasurable_sum (univ : Finset (Fin m)) (fun i _ => hLogMeas i) using 1
    funext sample
    simp only [Finset.sum_apply]
  have hExpMeas := (hSumMeas.div_const 8).exp.aestronglyMeasurable
  have hPoint : ∀ᵐ sample ∂μ,
      Real.exp ((∑ i : Fin m, Real.log (2 * (1 + f i sample) / |g i sample|)) / 8) ≤
        (2 : ℝ) ^ m * ((∏ i : Fin m, (1 + f i sample)) + ∏ i : Fin m, |g i sample| ^ (-(1 / 4 : ℝ))) := by
    filter_upwards [ae_all_iff.mpr hgNe] with sample hsample
    exact finite_log_ratio_point_bound m (fun i => f i sample) (fun i => g i sample)
      (fun i => hf₀ i sample) hsample
  have hEnv := (hA.add hB).const_mul ((2 : ℝ) ^ m)
  have hInt : Integrable (fun sample => Real.exp ((∑ i : Fin m, Real.log (2 * (1 + f i sample) / |g i sample|)) / 8)) μ := by
    apply hEnv.mono' hExpMeas
    filter_upwards [hPoint] with sample hsample
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hsample
  refine ⟨hInt, ?_⟩
  have h := integral_mono_ae hInt hEnv hPoint
  simp only [Pi.add_apply] at h
  rwa [integral_const_mul, integral_add hA hB] at h

end KacFiniteMomentLimitSet
