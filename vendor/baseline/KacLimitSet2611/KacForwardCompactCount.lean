import KacLimitSet2611.KacOriginDeterministicBound
import KacLimitSet2611.KacBadCellProbabilityRate

/-! For a fixed forward sequence the same nonzero coefficient anchors every
large degree. The logarithmic coefficient envelope makes the compact count negligible. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_forward_positive_compactCount_div_log_zero
    {ξ : ℕ → ℝ} (hξ : ∃ j, ξ j≠0) {A r : ℝ} (hA : 0 < A)
    (hcoeff : ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, |ξ j| ≤ A*Real.log ((n:ℝ)+1))
    (hr : 0 < r) (hr₁ : r < 1) :
    Tendsto (fun n : ℕ => (realRootCount (kacPolynomial ξ n) (Ioc 0 r):ℝ)/
      Real.log (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := hξ
  let R := (r+1)/2
  let D := -Real.log (r/R)
  let T (n : ℕ) := Real.log (n:ℝ)
  let l := ((Finset.range j).filter (fun k => ξ k≠0)).card
  let C := (l:ℝ)+(Real.log (A/|ξ j|)+Real.log 2+((l:ℝ)+1)*(-Real.log (1-R)))/D
  have hrR : r < R := by unfold R; linarith only [hr₁]
  have hR₀ := hr.trans hrR
  have hR₁ : R < 1 := by unfold R; linarith only [hr₁]
  have hD : 0 < D := neg_pos.mpr (Real.log_neg (div_pos hr hR₀) ((div_lt_one hR₀).mpr hrR))
  have hT : Tendsto T atTop atTop := tendsto_log_natCast_atTop
  have hi : Tendsto (fun n : ℕ => C/T n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hT).const_mul C
  have hh : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hupper : Tendsto (fun n : ℕ => C/T n + (Real.log (T n)/T n)/D) atTop (𝓝 0) := by
    simpa only [zero_div,zero_add,Function.comp_apply] using hi.add ((hh.comp hT).div_const D)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  · filter_upwards [hcoeff,eventually_ge_atTop j,eventually_ge_atTop (2:ℕ),
      hT.eventually (eventually_ge_atTop (1:ℝ))] with n hn hnj hn₂ ht
    let L := Real.log ((n:ℝ)+1)
    have ht₀ : 0 < T n := zero_lt_one.trans_le ht
    have hL : 0 < L := by
      apply Real.log_pos
      have h : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
      linarith only [h]
    have hlog : Real.log (A*L/|ξ j|) ≤ Real.log (A/|ξ j|)+Real.log 2+Real.log (T n) := by
      have hp : 0 < A/|ξ j| := div_pos hA (abs_pos.mpr hj)
      have h := Real.log_le_log hL (log_degree_succ_le_two_log hn₂)
      change Real.log L ≤ Real.log (2*T n) at h
      rw [Real.log_mul (by norm_num) ht₀.ne'] at h
      rw [show A*L/|ξ j|=(A/|ξ j|)*L by ring,Real.log_mul hp.ne' hL.ne']
      linarith only [h]
    have hk := realRootCount_compact_le_of_nonzero_coefficient hnj hj hn hr hrR hR₁
    change (realRootCount (kacPolynomial ξ n) (Ioc 0 r):ℝ) ≤
      (l:ℝ)+(Real.log (A*L/|ξ j|)+((l:ℝ)+1)*(-Real.log (1-R)))/D at hk
    have hh' := (add_le_add_right (div_le_div_of_nonneg_right
      (add_le_add_left hlog (((l:ℝ)+1)*(-Real.log (1-R)))) hD.le) (l:ℝ))
    calc
      _ ≤ (((l:ℝ)+(Real.log (A/|ξ j|)+Real.log 2+Real.log (T n)+((l:ℝ)+1)*(-Real.log (1-R)))/D))/T n :=
        div_le_div_of_nonneg_right (hk.trans hh') ht₀.le
      _ = _ := by unfold C; ring

end KacLimitSet2611
