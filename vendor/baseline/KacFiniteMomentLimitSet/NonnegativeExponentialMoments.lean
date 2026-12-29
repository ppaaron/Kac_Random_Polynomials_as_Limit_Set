import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace KacFiniteMomentLimitSet

theorem nonnegative_power_le_scaled_exponential {x L : ℝ} (hx : 0 ≤ x) (hL : 0 < L) (n : ℕ) :
    x ^ n ≤ (n.factorial : ℝ) * L ^ n * Real.exp (x / L) := by
  have hFact : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h := (div_le_iff₀ hFact).mp (Real.pow_div_factorial_le_exp (x / L) (div_nonneg hx hL.le) n)
  calc
    _ = (x / L) ^ n * L ^ n := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hL.ne')]
    _ ≤ (Real.exp (x / L) * (n.factorial : ℝ)) * L ^ n := mul_le_mul_of_nonneg_right h (pow_nonneg hL.le _)
    _ = _ := by ring

theorem nonnegative_power_moment_of_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y P) (hNonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    {L M : ℝ} (hL : 0 < L) (hExp : Integrable (fun ω => Real.exp (Y ω / L)) P)
    (hBound : (∫ ω, Real.exp (Y ω / L) ∂P) ≤ M) (n : ℕ) :
    Integrable (fun ω => Y ω ^ n) P ∧ (∫ ω, Y ω ^ n ∂P) ≤ M * (n.factorial : ℝ) * L ^ n := by
  have hPoint : ∀ᵐ ω ∂P, Y ω ^ n ≤ (n.factorial : ℝ) * L ^ n * Real.exp (Y ω / L) :=
    hNonneg.mono (fun ω hω => nonnegative_power_le_scaled_exponential hω hL n)
  have hInt : Integrable (fun ω => Y ω ^ n) P := by
    apply (hExp.const_mul ((n.factorial : ℝ) * L ^ n)).mono' (hY.aemeasurable.pow_const n).aestronglyMeasurable
    filter_upwards [hPoint, hNonneg] with ω hPoint hNonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hNonneg n)]
    exact hPoint
  refine ⟨hInt, ?_⟩
  have h := integral_mono_ae hInt (hExp.const_mul ((n.factorial : ℝ) * L ^ n)) hPoint
  rw [integral_const_mul] at h
  have hScale := mul_le_mul_of_nonneg_left hBound
    (mul_nonneg (Nat.cast_nonneg n.factorial) (pow_nonneg hL.le n))
  exact h.trans (hScale.trans_eq (by ring))

end KacFiniteMomentLimitSet
