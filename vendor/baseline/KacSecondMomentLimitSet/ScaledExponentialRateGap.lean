import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem eventually_exp_faster_le_scaled {a b C : ℝ} (hab : a < b) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-b*L) ≤ C*Real.exp (-a*L) := by
  have hLimit := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hab))
  filter_upwards [hLimit.eventually (eventually_le_nhds hC)] with L hL
  have h := mul_le_mul_of_nonneg_right hL (Real.exp_pos (-a*L)).le
  dsimp only [Function.comp_apply,id_eq] at h
  have hIdentity : Real.exp (-((b-a)*L))*Real.exp (-a*L) = Real.exp (-b*L) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rwa [hIdentity] at h

end KacSecondMomentLimitSet
