import Mathlib

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def finiteExponentFilter (E : Finset ℕ) : ℝ[X] :=
  ∏ j ∈ E, (X - C (j : ℝ))

noncomputable def filterAmplitudeScale (E : Finset ℕ) (R : ℝ) : ℝ := ∏ j ∈ E, (R + (j : ℝ))

theorem finiteExponentFilter_eval (E : Finset ℕ) (x : ℝ) :
    (finiteExponentFilter E).eval x = ∏ j ∈ E, (x - (j : ℝ)) := by
  simp only [finiteExponentFilter, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem filterAmplitudeScale_pos (E : Finset ℕ) {R : ℝ} (hR : 0 < R) : 0 < filterAmplitudeScale E R :=
  Finset.prod_pos (fun j _ => add_pos_of_pos_of_nonneg hR (Nat.cast_nonneg j))

theorem finiteExponentFilter_monic (E : Finset ℕ) : (finiteExponentFilter E).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)

theorem finiteExponentFilter_nonzero (E : Finset ℕ) : finiteExponentFilter E ≠ 0 := (finiteExponentFilter_monic E).ne_zero

theorem finiteExponentFilter_vanishes {E : Finset ℕ} {j : ℕ} (hj : j ∈ E) :
    (finiteExponentFilter E).eval (j : ℝ) = 0 := by
  rw [finiteExponentFilter_eval]
  exact Finset.prod_eq_zero hj (sub_self _)

theorem filter_factor_lower {R δ x j : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hx : x ≤ R) (hDist : δ ≤ |x - j|) :
    (δ / (δ + 2 * R)) * (R + j) ≤ |x - j| := by
  have hDen : 0 < δ + 2 * R := by linarith only [hR, hδ]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hDen).mpr
  have hAbs := neg_le_abs (x - j)
  have hδR := mul_le_mul_of_nonneg_left hDist (show 0 ≤ 2 * R by positivity)
  have hUpper : R + j ≤ 2 * R + |x - j| := by linarith only [hAbs, hx]
  have hMul := mul_le_mul_of_nonneg_left hUpper hδ.le
  nlinarith only [hδR, hMul]

theorem finiteExponentFilter_abs_le_scale (E : Finset ℕ) {R x : ℝ}
    (hx : 0 ≤ x) (hxR : x ≤ R) : |(finiteExponentFilter E).eval x| ≤ filterAmplitudeScale E R := by
  rw [finiteExponentFilter_eval, Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro j _
  apply abs_le.mpr
  constructor <;> linarith only [hx, hxR, Nat.cast_nonneg (α := ℝ) j]

theorem finiteExponentFilter_abs_ge_scale (E : Finset ℕ) {R δ x : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hxR : x ≤ R)
    (hDist : ∀ j ∈ E, δ ≤ |x - (j : ℝ)|) :
    filterAmplitudeScale E R * (δ / (δ + 2 * R)) ^ E.card ≤ |(finiteExponentFilter E).eval x| := by
  rw [finiteExponentFilter_eval, Finset.abs_prod]
  have hDen : 0 < δ + 2 * R := by linarith only [hR, hδ]
  calc
    _ = ∏ j ∈ E, (δ / (δ + 2 * R)) * (R + (j : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      exact mul_comm _ _
    _ ≤ _ := Finset.prod_le_prod (fun j _ => mul_nonneg (div_nonneg hδ.le hDen.le)
      (add_nonneg hR (Nat.cast_nonneg j))) (fun j hj => filter_factor_lower hR hδ hxR (hDist j hj))

theorem finiteExponentFilter_global_growth (E : Finset ℕ) {R x : ℝ}
    (hR : 0 < R) (hx : 0 ≤ x) :
    |(finiteExponentFilter E).eval x| ≤ filterAmplitudeScale E R * (1 + x / R) ^ E.card := by
  rw [finiteExponentFilter_eval, Finset.abs_prod]
  calc
    _ ≤ ∏ j ∈ E, (R + (j : ℝ)) * (1 + x / R) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro j _
      have hJ : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      have hExtra : 0 ≤ (j : ℝ) * (x / R) := mul_nonneg hJ (div_nonneg hx hR.le)
      have hCancel : R * (x / R) = x := by field_simp
      apply abs_le.mpr
      constructor <;> nlinarith only [hJ, hx, hR, hExtra, hCancel]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl

theorem finiteExponentFilter_global_exponential_growth (E : Finset ℕ) {R x : ℝ}
    (hR : 0 < R) (hx : 0 ≤ x) :
    |(finiteExponentFilter E).eval x| ≤ filterAmplitudeScale E R * Real.exp ((E.card : ℝ) * (x / R)) := by
  calc
    _ ≤ filterAmplitudeScale E R * (1 + x / R) ^ E.card := finiteExponentFilter_global_growth E hR hx
    _ ≤ filterAmplitudeScale E R * (Real.exp (x / R)) ^ E.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (x / R)]) _)
        (filterAmplitudeScale_pos E hR).le
    _ = _ := by rw [Real.exp_nat_mul]

end KacFiniteMomentLimitSet
