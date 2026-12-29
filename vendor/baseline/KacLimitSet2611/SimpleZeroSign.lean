import Mathlib

/-! A strict sign change detects a root, and an isolated simple root forces a sign change. -/

open Set

namespace KacLimitSet2611

theorem exists_zero_Icc_of_endpoint_mul_neg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hs : f a * f b < 0) :
    ∃ r ∈ Icc a b, f r = 0 := by
  rcases mul_neg_iff.mp hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact intermediate_value_Icc' hab hf ⟨hb.le,ha.le⟩
  · exact intermediate_value_Icc hab hf ⟨ha.le,hb.le⟩

theorem endpoint_mul_neg_of_unique_simple_zero {f : ℝ → ℝ} {a b r : ℝ}
    (hf : Continuous f) (hr : r ∈ Ioo a b) (hfr : f r = 0) (hd : deriv f r ≠ 0)
    (hu : ∀ s ∈ Icc a b, f s = 0 → s = r) : f a * f b < 0 := by
  let g := dslope f r
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases h : s = r
    · subst s
      exact continuousAt_dslope_same.mpr (differentiableAt_of_deriv_ne_zero hd)
    · exact (continuousAt_dslope_of_ne h).mpr hf.continuousAt
  have hfg (s : ℝ) : (s-r)*g s = f s := by
    simpa only [g, smul_eq_mul, hfr, sub_zero] using sub_smul_dslope f r s
  have hn (s : ℝ) (hs : s ∈ Icc a b) : g s ≠ 0 := by
    intro hz
    have hz' : f s = 0 := (hfg s).symm.trans (by rw [hz,mul_zero])
    exact hd (by simpa only [g,hu s hs hz',dslope_same] using hz)
  have hab : a ≤ b := (hr.1.trans hr.2).le
  have hprod : 0 < g a * g b := by
    have hne := mul_ne_zero (hn a (left_mem_Icc.mpr hab)) (hn b (right_mem_Icc.mpr hab))
    apply lt_of_le_of_ne _ hne.symm
    by_contra! h
    obtain ⟨s,hs,hz⟩ := exists_zero_Icc_of_endpoint_mul_neg hab hg.continuousOn h
    exact hn s hs hz
  rw [← hfg a, ← hfg b]
  calc
    ((a-r)*g a)*((b-r)*g b) = ((a-r)*(b-r))*(g a*g b) := by ring
    _ < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hr.1) (sub_pos.mpr hr.2)) hprod

end KacLimitSet2611
