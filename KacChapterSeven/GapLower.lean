import KacChapterSeven.FullGaps

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem gap_asymptotic {L c : ℝ} (hL : 30 ≤ L) (hc : 0 < c)
    (h : c < gapShare L*(1/π)) :
    ∃ d < 2*L*(1/π), ∀ᶠ k : ℕ in atTop, c*clusterTime L (k+2) ≤ d*((k:ℝ)+1)^2 := by
  let A := (4.1+4*L)/2
  have ha : 0 < A := by unfold A; linarith
  have he : gapShare L * A = 2*L := by
    unfold gapShare rho A
    have h₀ : 0 < 4*L+4.1 := by linarith
    field_simp
    ring
  have hu : c*A < 2*L*(1/π) := by
    rw [← he,mul_right_comm (gapShare L)]
    exact mul_lt_mul_of_pos_right h ha
  obtain ⟨d,hd,hd'⟩ := exists_between hu
  refine ⟨d,hd',?_⟩
  filter_upwards [width_growth.eventually
    (eventually_ge_atTop ((4.1*c+5*c*A)/(d-c*A)))] with k hk
  have ht := (div_le_iff₀ (sub_pos.mpr hd)).mp hk
  have hv : clusterTime L (k+2) = 4.1+A*(width k+1)*(width k+2) := by
    unfold clusterTime A width
    push_cast
    ring
  rw [hv]
  change _ ≤ d * width k ^ 2
  linarith only [mul_le_mul_of_nonneg_left ht (width_pos k).le,
    mul_le_mul_of_nonneg_left (width_ge k) hc.le,
    mul_le_mul_of_nonneg_left (width_ge k) (mul_pos hc ha).le]

theorem all_degree_gap_lower {m b : Path} {L c : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hc : c < gapShare L*(1/π)) :
    ∀ᵐ u ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ n : ℕ in atTop,
      c*Real.log n ≤ (realRootCount (kacPolynomial u n) (gapRegion m):ℝ) := by
  by_cases h : c ≤ 0
  · filter_upwards with u
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_nonpos_of_nonpos_of_nonneg h (Real.log_nonneg (by exact_mod_cast hn))).trans
      (Nat.cast_nonneg _)
  have hc' := lt_of_not_ge h
  obtain ⟨d,hd,hk⟩ := gap_asymptotic hL hc' hc
  have hf := byDegree_preserving hp hL
  rw [← hf.map_eq]
  apply (ae_map_iff hf.measurable.aemeasurable ?_).mpr
  · filter_upwards [full_gaps hp hL hd] with w hw
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hk.and ((tendsto_add_atTop_nat 1).eventually hw))
    filter_upwards [cluster_window hp hL K,eventually_gt_atTop 0] with n hn hn'
    obtain ⟨k,hk₀,h₁,h₂,_⟩ := hn
    obtain ⟨ht,hu⟩ := hK k hk₀
    rw [cluster_time_eq hp] at h₂
    have hlog := (Real.log_lt_iff_lt_exp (by positivity : 0 < (n:ℝ))).mpr h₂
    apply (mul_le_mul_of_nonneg_left hlog.le hc'.le).trans
    apply ht.trans
    simpa only [Nat.cast_add,Nat.cast_one] using hu n h₁
  simp only [eventually_atTop,setOf_exists,setOf_forall]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const ?_
  exact (Measurable.of_discrete : Measurable (fun t : ℕ => (t:ℝ))).comp (gap_count_meas _ _)

theorem gap_lower {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) : GapLower L m b := by
  intro ε hε
  filter_upwards [all_degree_gap_lower hp hL (sub_lt_self _ hε)] with u hu
  filter_upwards [degree_growth.eventually hu] with v hv
  rw [dyadicLogScale_eq]
  push_cast at hv
  rw [Real.log_pow] at hv
  exact hv

end KacChapterSeven
