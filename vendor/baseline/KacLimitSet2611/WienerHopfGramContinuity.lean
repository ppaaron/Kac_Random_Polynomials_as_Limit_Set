import KacLimitSet2611.WienerHopfGram

/-! Uniform convergence of log determinants on bounded nonnegative tilt intervals.
Uniformity is in the tilt parameter at fixed interval length, not as L tends to infinity. -/

open Matrix Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem continuous_whGramSectionDet (L : ℝ) (N : ℕ) :
    Continuous (fun q => whGramSectionDet L q N) := by
  simp only [whGramSectionDet_eq_det]
  exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det

theorem continuousOn_log_whGramSectionDet (L : ℝ) (N : ℕ) :
    ContinuousOn (fun q => Real.log (whGramSectionDet L q N)) (Ici 0) := by
  apply (continuous_whGramSectionDet L N).continuousOn.log
  intro q hq
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (whGramSectionDet_one_le L q hq N))

theorem tendstoUniformlyOn_log_whGramSectionDet (L : ℝ) (hL : 0 ≤ L) (Q : ℝ) :
    TendstoUniformlyOn (fun N q => Real.log (whGramSectionDet L q N))
      (fun q => Real.log (whGramDetLimit L q)) atTop (Icc 0 Q) := by
  have ht : Tendsto (fun N => (Q*L/Real.pi)*(Real.tanh L ^ N)^2) atTop (𝓝 0) := by
    convert (tendsto_whFeatureSection_geometric_bound L).const_mul Q using 1
    · ext N
      ring
    · simp
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with N hN
  intro q hq
  rw [Real.dist_eq]
  apply (whGramDetLimit_log_error_geometric L q hL hq.1 N).trans_lt
  have hh : (q*L/Real.pi)*(Real.tanh L ^ N)^2 ≤ (Q*L/Real.pi)*(Real.tanh L ^ N)^2 := by
    gcongr
    exact hq.2
  exact hh.trans_lt hN

theorem continuousOn_log_whGramDetLimit (L : ℝ) (hL : 0 ≤ L) (Q : ℝ) :
    ContinuousOn (fun q => Real.log (whGramDetLimit L q)) (Icc 0 Q) := by
  apply (tendstoUniformlyOn_log_whGramSectionDet L hL Q).continuousOn
  exact (Eventually.of_forall (fun N => (continuousOn_log_whGramSectionDet L N).mono
    (fun _ h => h.1))).frequently

theorem continuousOn_whGramDetLimit (L : ℝ) (hL : 0 ≤ L) (Q : ℝ) :
    ContinuousOn (whGramDetLimit L) (Icc 0 Q) := by
  simpa only [Function.comp_def, Real.exp_log (whGramDetLimit_pos L _)] using
    Real.continuous_exp.comp_continuousOn (continuousOn_log_whGramDetLimit L hL Q)

end KacLimitSet2611
