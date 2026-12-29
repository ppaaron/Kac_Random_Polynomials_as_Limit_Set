import Mathlib

set_option autoImplicit false

namespace KacSecondMomentLimitSet

noncomputable def endpointDecayRate : ℝ := Real.log (3 / 2 : ℝ) / 2

theorem endpointDecayRate_pos : 0 < endpointDecayRate :=
  half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))

noncomputable def endpointPrefixHeight (m : ℕ) (h : ℕ) : ℝ :=
  Real.sqrt (m : ℝ) * Real.exp (endpointDecayRate * (h : ℝ)) / (16 * Real.exp 1)

theorem endpointPrefixHeight_pos {m : ℕ} (hm : 0 < m) (h : ℕ) : 0 < endpointPrefixHeight m h := by
  have hRoot : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  unfold endpointPrefixHeight
  positivity

theorem endpoint_geometric_decay_identity (h : ℕ) :
    Real.exp (endpointDecayRate * (h : ℝ)) * (2 / 3 : ℝ) ^ h = Real.exp (-(endpointDecayRate * (h : ℝ))) := by
  have hRatio : (2 / 3 : ℝ) = Real.exp (-2 * endpointDecayRate) := by
    unfold endpointDecayRate
    rw [show -2 * (Real.log (3 / 2 : ℝ) / 2) = -Real.log (3 / 2 : ℝ) by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  rw [hRatio, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem endpoint_height_anchor_radius_bound {m₀ m : ℕ} (hm : m₀ ≤ m) (h : ℕ) :
    (8 * (2 * endpointPrefixHeight m₀ h)) * (2 / 3 : ℝ) ^ h ≤
        Real.sqrt (m : ℝ) * Real.exp (-(endpointDecayRate * (h : ℝ))) ∧
    (6 * Real.exp 1 * (2 * endpointPrefixHeight m₀ h)) * (2 / 3 : ℝ) ^ h ≤
        Real.sqrt (m : ℝ) * Real.exp (-(endpointDecayRate * (h : ℝ))) := by
  have hH : 0 ≤ endpointPrefixHeight m₀ h := by unfold endpointPrefixHeight; positivity
  have hRoot : Real.sqrt (m₀ : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)
  have hExp : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
  have hCommon : (16 * Real.exp 1 * endpointPrefixHeight m₀ h) * (2 / 3 : ℝ) ^ h =
      Real.sqrt (m₀ : ℝ) * Real.exp (-(endpointDecayRate * (h : ℝ))) := by
    unfold endpointPrefixHeight
    rw [show (16 * Real.exp 1 * (Real.sqrt (m₀ : ℝ) * Real.exp (endpointDecayRate * (h : ℝ)) / (16 * Real.exp 1))) *
        (2 / 3 : ℝ) ^ h = Real.sqrt (m₀ : ℝ) * (Real.exp (endpointDecayRate * (h : ℝ)) * (2 / 3 : ℝ) ^ h) by
      field_simp <;> ring, endpoint_geometric_decay_identity]
  have hTarget := mul_le_mul_of_nonneg_right hRoot (Real.exp_pos (-(endpointDecayRate * (h : ℝ)))).le
  constructor
  · apply (mul_le_mul_of_nonneg_right (show 8 * (2 * endpointPrefixHeight m₀ h) ≤ 16 * Real.exp 1 * endpointPrefixHeight m₀ h by
      have hh := mul_le_mul_of_nonneg_right hExp hH
      nlinarith only [hh]) (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ h)).trans
    rwa [hCommon]
  · apply (mul_le_mul_of_nonneg_right (show 6 * Real.exp 1 * (2 * endpointPrefixHeight m₀ h) ≤ 16 * Real.exp 1 * endpointPrefixHeight m₀ h by
      have hh := mul_nonneg (Real.exp_pos (1 : ℝ)).le hH
      nlinarith only [hh]) (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ h)).trans
    rwa [hCommon]

theorem endpoint_prefix_height_cost {m : ℕ} (hm : 0 < m) (h : ℕ) (K : ℝ) :
    4 * K / endpointPrefixHeight m h ^ 2 =
      1024 * Real.exp 1 ^ 2 * (K / (m : ℝ)) * Real.exp (-(2 * endpointDecayRate * (h : ℝ))) := by
  have hmReal : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hExp : Real.exp (2 * endpointDecayRate * (h : ℝ)) = Real.exp (endpointDecayRate * (h : ℝ)) ^ 2 := by
    rw [show 2 * endpointDecayRate * (h : ℝ) = ((2 : ℕ) : ℝ) * (endpointDecayRate * (h : ℝ)) by push_cast; ring,
      Real.exp_nat_mul]
  unfold endpointPrefixHeight
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.exp_neg, hExp]
  field_simp
  ring

end KacSecondMomentLimitSet
