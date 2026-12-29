import KacLimitSet2611.TaylorMomentReplacement

/-! The local Taylor bound used in the drift estimate. -/
open Set
open scoped Topology

namespace KacLimitSet2611

theorem abs_sub_momentTaylorTwo_le_on_segment {f : ℝ → ℝ} {M z x : ℝ}
    (hf : ∀ u ∈ uIcc z (z+x), ContDiffAt ℝ 3 f u)
    (hM : ∀ u ∈ uIcc z (z+x), |iteratedDeriv 3 f u| ≤ M) :
    |f (z+x)-momentTaylorTwo f z x| ≤ M*|x|^3/6 := by
  by_cases h : x=0
  · simp [h,momentTaylorTwo]
  let S := uIcc z (z+x)
  have hz : z≠z+x := by intro he; apply h; linarith
  have hS : UniqueDiffOn ℝ S := by
    change UniqueDiffOn ℝ (Icc (min z (z+x)) (max z (z+x)))
    apply uniqueDiffOn_Icc
    by_cases hle : z≤z+x
    · rw [min_eq_left hle,max_eq_right hle]
      exact lt_of_le_of_ne hle hz
    · have hh := lt_of_not_ge hle
      rw [min_eq_right hh.le,max_eq_left hh.le]
      exact hh
  have hzS : z∈S := left_mem_uIcc
  have hI1 : iteratedDerivWithin 1 f S z=iteratedDeriv 1 f z :=
    iteratedDerivWithin_eq_iteratedDeriv hS ((hf z hzS).of_le (by norm_num)) hzS
  have hI2 : iteratedDerivWithin 2 f S z=iteratedDeriv 2 f z :=
    iteratedDerivWithin_eq_iteratedDeriv hS ((hf z hzS).of_le (by norm_num)) hzS
  obtain ⟨u,hub,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hz
    (fun y hy => (hf y hy).contDiffWithinAt)
  have hTaylor : taylorWithinEval f 2 S z (z+x)=momentTaylorTwo f z x := by
    rw [show (2:ℕ)=1+1 by decide,taylorWithinEval_succ,
      show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval]
    rw [show z+x-z=x by ring]
    norm_num [hI1,hI2,momentTaylorTwo,smul_eq_mul]
    ring
  change f (z+x)-taylorWithinEval f 2 S z (z+x) = _ at hu
  rw [hTaylor,show z+x-z=x by ring] at hu
  rw [hu]
  norm_num [abs_mul,abs_div,abs_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM u (Ioo_subset_Icc_self hub))
    (pow_nonneg (abs_nonneg _) _)) (by norm_num)

end KacLimitSet2611

