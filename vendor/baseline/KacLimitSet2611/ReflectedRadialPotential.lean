import KacLimitSet2611.LindleyTransition
import Mathlib

/-! Euclidean squared radius and a nonnegative radial potential for the
coordinatewise clipped walk. -/
open Set MeasureTheory

namespace KacLimitSet2611

def pairSqLength (w : ℝ × ℝ) : ℝ := w.1^2+w.2^2

def pairDot (w z : ℝ × ℝ) : ℝ := w.1*z.1+w.2*z.2

noncomputable def lindleyRadius (w : ℝ × ℝ) : ℝ := 1+pairSqLength w

noncomputable def lindleyPotential (a : ℝ) (w : ℝ × ℝ) : ℝ :=
  1+Real.log (lindleyRadius w)-(lindleyRadius w)^(-a)

theorem pairSqLength_nonneg (w : ℝ × ℝ) : 0≤pairSqLength w :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem one_le_lindleyRadius (w : ℝ × ℝ) : 1≤lindleyRadius w :=
  le_add_of_nonneg_right (pairSqLength_nonneg w)

theorem lindleyRadius_pos (w : ℝ × ℝ) : 0<lindleyRadius w :=
  zero_lt_one.trans_le (one_le_lindleyRadius w)

theorem continuous_pairSqLength : Continuous pairSqLength :=
  (continuous_fst.pow 2).add (continuous_snd.pow 2)

theorem continuous_lindleyRadius : Continuous lindleyRadius :=
  continuous_const.add continuous_pairSqLength

theorem measurable_lindleyPotential (a : ℝ) : Measurable (lindleyPotential a) := by
  unfold lindleyPotential
  have h : Continuous (fun w : ℝ × ℝ => lindleyRadius w ^ (-a)) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (lindleyRadius_pos w).ne')).comp
      continuous_lindleyRadius.continuousAt
  exact (measurable_const.add continuous_lindleyRadius.measurable.log).sub h.measurable

theorem norm_toLp_pair_eq_sqrt (w : ℝ × ℝ) :
    ‖WithLp.toLp 2 w‖ = Real.sqrt (pairSqLength w) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [pairSqLength,WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs]

theorem abs_pairDot_le_sqrt (w z : ℝ × ℝ) :
    |pairDot w z|≤Real.sqrt (pairSqLength w)*Real.sqrt (pairSqLength z) := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (pairSqLength_nonneg w),Real.sq_sqrt (pairSqLength_nonneg z)]
  unfold pairDot pairSqLength
  nlinarith only [sq_nonneg (w.1*z.2-w.2*z.1)]

theorem lindleyRadius_sub (w z : ℝ × ℝ) :
    lindleyRadius (w-z)=lindleyRadius w-2*pairDot w z+pairSqLength z := by
  simp only [lindleyRadius,pairSqLength,pairDot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem lindleyRadius_reflection_le_unclipped (w z : ℝ × ℝ) :
    lindleyRadius (reflectedNoiseStep w z) ≤ lindleyRadius (w-z) := by
  have h (t : ℝ) : (max 0 t)^2 ≤ t^2 := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]
    · rw [max_eq_left (le_of_lt (lt_of_not_ge ht)),zero_pow (by decide : (2:ℕ)≠0)]
      exact sq_nonneg _
  exact add_le_add_right (add_le_add (h (w.1-z.1)) (h (w.2-z.2))) 1

theorem lindleyPotential_mono_radius {a : ℝ} (ha : 0≤a) {w z : ℝ × ℝ}
    (h : lindleyRadius w≤lindleyRadius z) :
    lindleyPotential a w≤lindleyPotential a z :=
  sub_le_sub (add_le_add_right (Real.log_le_log (lindleyRadius_pos w) h) 1)
    (Real.rpow_le_rpow_of_nonpos (lindleyRadius_pos w) h (neg_nonpos.mpr ha))

theorem lindleyPotential_reflection_le_unclipped {a : ℝ} (ha : 0≤a) (w z : ℝ × ℝ) :
    lindleyPotential a (reflectedNoiseStep w z)≤lindleyPotential a (w-z) :=
  lindleyPotential_mono_radius ha (lindleyRadius_reflection_le_unclipped w z)

theorem log_radius_le_lindleyPotential {a : ℝ} (ha : 0≤a) (w : ℝ × ℝ) :
    Real.log (lindleyRadius w)≤lindleyPotential a w := by
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < (1:ℝ) by norm_num)
    (one_le_lindleyRadius w) (neg_nonpos.mpr ha)
  rw [Real.one_rpow] at h
  unfold lindleyPotential
  linarith

theorem lindleyPotential_nonneg {a : ℝ} (ha : 0≤a) (w : ℝ × ℝ) :
    0≤lindleyPotential a w :=
  (Real.log_nonneg (one_le_lindleyRadius w)).trans (log_radius_le_lindleyPotential ha w)

theorem lindleyPotential_le_radius (a : ℝ) (w : ℝ × ℝ) :
    lindleyPotential a w≤lindleyRadius w := by
  have h := Real.log_le_sub_one_of_pos (lindleyRadius_pos w)
  have hp := Real.rpow_nonneg (lindleyRadius_pos w).le (-a)
  unfold lindleyPotential
  linarith only [h,hp]

theorem radius_le_exp_of_potential_le {a B : ℝ} (ha : 0≤a) {w : ℝ × ℝ}
    (h : lindleyPotential a w ≤ B) : lindleyRadius w ≤ Real.exp B :=
  (Real.log_le_iff_le_exp (lindleyRadius_pos w)).1 ((log_radius_le_lindleyPotential ha w).trans h)

end KacLimitSet2611

