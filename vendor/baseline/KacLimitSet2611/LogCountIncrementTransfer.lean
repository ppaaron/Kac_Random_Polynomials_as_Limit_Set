import KacLimitSet2611.MainWindowDegreeIncrement

/-! Passing consecutive count differences through an o(log n) comparison,
and changing the normalization between consecutive indices. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_log_count_increment_transfer {f g : ℕ → ℝ}
    (hcomp : Tendsto (fun n => f n/Real.log (n:ℝ)-g n/Real.log (n:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun n => (g (n+1)-g n)/Real.log (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (f (n+1)-f n)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hs := ((hcomp.comp (tendsto_add_atTop_nat 1)).mul tendsto_log_succ_div_log).sub hcomp
  have h := hg.add hs
  rw [zero_mul,sub_zero,zero_add] at h
  refine h.congr' ?_
  have he := tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (0:ℝ))
  filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he] with n hn hn'
  dsimp only [Function.comp_apply]
  field_simp [hn.ne',hn'.ne']
  ring

private theorem tendsto_log_scale_drift {f : ℕ → ℝ}
    (hlo : ∀ n, 0≤f n) (hhi : IsBoundedUnder (· ≤ ·) atTop f) :
    Tendsto (fun n => (Real.log ((n+1:ℕ):ℝ)/Real.log (n:ℝ)-1)*f (n+1)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hhi
  change ∀ᶠ n : ℕ in atTop, f n≤B at hB
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  have h := ((tendsto_log_succ_div_log.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs).const_mul C
  rw [sub_self,abs_zero,mul_zero] at h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hB,h.eventually (eventually_lt_nhds hε)]
    with n hn hsmall
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (hlo (n+1))]
  refine lt_of_le_of_lt ?_ hsmall
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hn.trans (le_max_left _ _)) (abs_nonneg _)

theorem tendsto_log_count_increment_iff_normalized {u : ℕ → ℝ}
    (hlo : ∀ n, 0≤u n)
    (hhi : IsBoundedUnder (· ≤ ·) atTop (fun n => u n/Real.log (n:ℝ))) :
    Tendsto (fun n => (u (n+1)-u n)/Real.log (n:ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun n => u (n+1)/Real.log ((n+1:ℕ):ℝ)-u n/Real.log (n:ℝ)) atTop (𝓝 0) := by
  let f (n : ℕ) := u n/Real.log (n:ℝ)
  let d (n : ℕ) := (Real.log ((n+1:ℕ):ℝ)/Real.log (n:ℝ)-1)*f (n+1)
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_log_scale_drift (fun n => div_nonneg (hlo n) (Real.log_natCast_nonneg n)) hhi
  have he := tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (0:ℝ))
  have hE : ∀ᶠ n : ℕ in atTop, (u (n+1)-u n)/Real.log (n:ℝ) =
      (f (n+1)-f n)+d n := by
    filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he] with n hn hn'
    dsimp only [f,d]
    field_simp [hn.ne',hn'.ne']
    ring
  constructor
  · intro h
    have hh := h.sub hd
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hE] with n hn
    change (u (n+1)-u n)/Real.log (n:ℝ)-d n = f (n+1)-f n
    rw [hn,add_sub_cancel_right]
  · intro h
    have hh := h.add hd
    rw [add_zero] at hh
    exact hh.congr' (hE.mono (fun _ hn => hn.symm))

end KacLimitSet2611
