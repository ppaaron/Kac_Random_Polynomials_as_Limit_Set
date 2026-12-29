import KacLimitSet2611.GaussianDerivCovariance
import KacLimitSet2611.PressureKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacSecondMomentLimitSet

theorem gaussianJetL2_inner_abs_bound (s t : ℝ ⊕ ℝ) :
    |⟪gaussianJetL2 s, gaussianJetL2 t⟫| ≤
      4 * Real.exp (-|s.elim id id - t.elim id id|) := by
  have hSech (x : ℝ) : 0 ≤ (Real.cosh x)⁻¹ := (inv_pos.mpr (Real.cosh_pos x)).le
  have hUnit (x : ℝ) : (Real.cosh x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  have hValue (u v : ℝ) : |⟪gaussianSechL2 u, gaussianSechL2 v⟫| ≤ 4 * Real.exp (-|u - v|) := by
    rw [gaussianSechL2_inner, abs_of_nonneg (hSech _)]
    have hh := inv_cosh_le_exp_abs (u - v)
    nlinarith only [hh, Real.exp_pos (-|u - v|)]
  have hCross (u v : ℝ) : |⟪gaussianSechDerivL2 u, gaussianSechL2 v⟫| ≤ 4 * Real.exp (-|u - v|) := by
    rw [gaussianSechDerivL2_value_inner, abs_mul, abs_neg, abs_of_nonneg (hSech _)]
    have hh := mul_le_mul_of_nonneg_right (Real.abs_tanh_lt_one (u - v)).le (hSech (u - v))
    have he := inv_cosh_le_exp_abs (u - v)
    nlinarith only [hh, he, Real.exp_pos (-|u - v|)]
  rcases s with u | u <;> rcases t with v | v
  · exact hValue u v
  · rw [show gaussianJetL2 (Sum.inl u) = gaussianSechL2 u from rfl,
      show gaussianJetL2 (Sum.inr v) = gaussianSechDerivL2 v from rfl, real_inner_comm]
    simpa only [Sum.elim_inl, Sum.elim_inr, id_eq, abs_sub_comm] using hCross v u
  · exact hCross u v
  · change |⟪gaussianSechDerivL2 u, gaussianSechDerivL2 v⟫| ≤ 4 * Real.exp (-|u - v|)
    rw [gaussianSechDerivL2_inner, abs_mul, abs_of_nonneg (hSech _)]
    have hSq : (Real.cosh (u - v))⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (hSech _) (hUnit _)
    have htSq : Real.tanh (u - v) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le
    have hDiff : |(Real.cosh (u - v))⁻¹ ^ 2 - Real.tanh (u - v) ^ 2| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith only [hSq, htSq, sq_nonneg ((Real.cosh (u - v))⁻¹), sq_nonneg (Real.tanh (u - v))]
    have hMul := mul_le_mul_of_nonneg_right hDiff (hSech (u - v))
    have hExp := inv_cosh_le_exp_abs (u - v)
    nlinarith only [hMul, hExp]

theorem gaussianJetL2_same_time_orthonormal (u : ℝ) (s t : Bool) :
    ⟪gaussianJetL2 (if s = true then Sum.inr u else Sum.inl u),
      gaussianJetL2 (if t = true then Sum.inr u else Sum.inl u)⟫ =
      if s = t then (1 : ℝ) else 0 := by
  cases s <;> cases t
  · change ⟪gaussianSechL2 u, gaussianSechL2 u⟫ = 1
    rw [gaussianSechL2_inner]
    simp
  · change ⟪gaussianSechL2 u, gaussianSechDerivL2 u⟫ = 0
    rw [real_inner_comm, gaussianSechDerivL2_value_inner]
    simp
  · change ⟪gaussianSechDerivL2 u, gaussianSechL2 u⟫ = 0
    rw [gaussianSechDerivL2_value_inner]
    simp
  · change ⟪gaussianSechDerivL2 u, gaussianSechDerivL2 u⟫ = 1
    rw [gaussianSechDerivL2_inner]
    simp

end KacSecondMomentLimitSet
