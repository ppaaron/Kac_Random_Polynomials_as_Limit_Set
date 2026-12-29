import Mathlib

set_option autoImplicit false

open MeasureTheory Finset

namespace KacFiniteMomentLimitSet

theorem nonnegative_fin_product_le_mean_powers {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * x i ^ m := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm₀.ne']
  have h := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin m))
    (fun _ => (m : ℝ)⁻¹) (fun i => x i ^ m) (fun _ _ => inv_nonneg.mpr hm₀.le)
    hw (fun i _ => pow_nonneg (hx i) m)
  have hRoot (i : Fin m) : (x i ^ m) ^ ((m : ℝ)⁻¹) = x i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), mul_inv_cancel₀ hm₀.ne', Real.rpow_one]
  simpa only [hRoot] using h

theorem finite_nonnegative_product_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (f : Fin m → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hNonneg : ∀ i sample, 0 ≤ f i sample) (B : ℝ)
    (hMom : ∀ i, Integrable (fun sample => f i sample ^ m) μ ∧
      (∫ sample, f i sample ^ m ∂μ) ≤ B) :
    Integrable (fun sample => ∏ i : Fin m, f i sample) μ ∧
      (∫ sample, ∏ i : Fin m, f i sample ∂μ) ≤ B := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hPoint (sample : Ω) := nonnegative_fin_product_le_mean_powers hm (fun i => f i sample)
    (fun i => hNonneg i sample)
  have hMeanInt : Integrable (fun sample => ∑ i : Fin m, (m : ℝ)⁻¹ * f i sample ^ m) μ :=
    integrable_finset_sum _ (fun i _ => (hMom i).1.const_mul _)
  have hProdMeas : AEStronglyMeasurable (fun sample => ∏ i : Fin m, f i sample) μ :=
    by
      convert (Finset.aemeasurable_prod (univ : Finset (Fin m))
        (fun i _ => (hf i).aemeasurable)).aestronglyMeasurable using 1
      funext sample
      simp only [Finset.prod_apply]
  have hProdInt : Integrable (fun sample => ∏ i : Fin m, f i sample) μ := by
    apply hMeanInt.mono' hProdMeas
    exact ae_of_all _ (fun sample => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg (fun i _ => hNonneg i sample))]
      exact hPoint sample)
  refine ⟨hProdInt, ?_⟩
  have h := integral_mono hProdInt hMeanInt hPoint
  rw [integral_finset_sum _ (fun i _ => (hMom i).1.const_mul _)] at h
  simp only [integral_const_mul] at h
  calc
    _ ≤ _ := h
    _ ≤ ∑ _i : Fin m, (m : ℝ)⁻¹ * B :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hMom i).2 (inv_nonneg.mpr hm₀.le))
    _ = B := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hm₀.ne', one_mul]

theorem nonnegative_one_add_power_bound {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ (2 : ℝ) ^ n * (1 + x ^ n) := by
  rcases le_total x 1 with h | h
  · have hPow : (1 + x) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [h]) n
    exact hPow.trans (le_mul_of_one_le_right (by positivity) (by linarith only [pow_nonneg hx n]))
  · have hPow : (1 + x) ^ n ≤ (2 * x) ^ n :=
      pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [h]) n
    rw [mul_pow] at hPow
    exact hPow.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) (by positivity))

end KacFiniteMomentLimitSet
