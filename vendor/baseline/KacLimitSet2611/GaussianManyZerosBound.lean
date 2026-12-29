import KacLimitSet2611.AnalyticDiskZeroBound
import KacLimitSet2611.GaussianComplexSeries
import KacLimitSet2611.GaussianZeroSeriesBridge

/-! Many actual zeros on a fixed compact interval force all process values there
to be small on the event of a bounded coefficient envelope. -/

open MeasureTheory Set Metric

namespace KacLimitSet2611

theorem gaussianRegularProcess_small_of_many_zeros_ae {L R : ℝ} (hL : 0 ≤ L)
    (hrR : Real.tanh L < R) (hR1 : R < 1) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ (T : ℝ) (n : ℕ), 0 ≤ T →
      (∀ j : ℕ, |ω j| ≤ T * ((j : ℝ)+1)) → n ≤ gaussianIntervalZeroCount 0 L ω →
      ∀ u ∈ Icc 0 L, |gaussianRegularProcess u ω| ≤
        T * (∑' j : ℕ, ((j : ℝ)+1) * R^j) * (Real.tanh L / R)^n := by
  filter_upwards [gaussianComplexPowerSeries_analytic_ae, gaussianRegularProcess_powerSeries_ae]
    with ω hanalytic hpath
  intro T n hT hω hn u hu
  let zeros := {v | v ∈ Icc 0 L ∧ gaussianRegularProcess v ω = 0}
  have hf : zeros.Finite := gaussianIntervalZeroCount_finite _ _ _
  have hcard : n ≤ hf.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card zeros hf]
    exact hn
  obtain ⟨roots, hsub, hlen⟩ := Finset.exists_subset_card_eq hcard
  let sites := (roots.sort (· ≤ ·)).map Real.tanh
  have hnSites : sites.length = n := by simp [sites, hlen]
  have hnodup : sites.Nodup := (roots.sort_nodup _).map Real.tanh_injective
  have hsites : ∀ x ∈ sites, x ∈ Icc 0 (Real.tanh L) ∧
      gaussianComplexPowerSeries ω (x : ℂ) = 0 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hz : v ∈ zeros := hf.mem_toFinset.mp (hsub ((Finset.mem_sort _).mp hv))
    have hvI : v ∈ Icc 0 L := hz.1
    have hz' : (Real.cosh v)⁻¹ * gaussianPowerSeries ω (Real.tanh v) = 0 :=
      (hpath v).symm.trans hz.2
    have hp := (mul_eq_zero.mp hz').resolve_left (inv_ne_zero (Real.cosh_pos v).ne')
    refine ⟨⟨?_, real_tanh_strictMono.monotone hvI.2⟩, ?_⟩
    · simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone hvI.1
    · rw [gaussianComplexPowerSeries_ofReal, hp, Complex.ofReal_zero]
  have hr : 0 ≤ Real.tanh L := by
    simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone hL
  have ha : AnalyticOnNhd ℂ (gaussianComplexPowerSeries ω) (closedBall 0 R) :=
    hanalytic.mono (fun z hz => (mem_closedBall.mp hz).trans_lt hR1)
  have hM (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
      ‖gaussianComplexPowerSeries ω z‖ ≤ T * (∑' j : ℕ, ((j : ℝ)+1) * R^j) :=
    gaussianComplexPowerSeries_norm_le_of_coeff_bound ω (hr.trans hrR.le) hR1 hT
      (by simpa only [mem_sphere, dist_zero_right] using (le_of_eq (mem_sphere.mp hz))) hω
  have ht : Real.tanh u ∈ Icc 0 (Real.tanh L) := ⟨by
    simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone hu.1,
    real_tanh_strictMono.monotone hu.2⟩
  have hbound := analytic_disk_real_zero_list_bound hr hrR ha hM hnodup hsites ht
  rw [hnSites, gaussianComplexPowerSeries_ofReal, Complex.norm_real, Real.norm_eq_abs] at hbound
  rw [hpath, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos u).le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_cosh u))).trans hbound

end KacLimitSet2611
