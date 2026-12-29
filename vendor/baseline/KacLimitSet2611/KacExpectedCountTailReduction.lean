import KacLimitSet2611.KacMeanUniformIntegrability

/-! Bounded truncations already have the required mean. The exact
first moment is equivalent to the disappearance of the integrated
excess above any fixed threshold larger than the ordinary density. -/
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace KacLimitSet2611

theorem iidKac_capped_normalized_mean_tendsto
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hT : TendstoInMeasure (iidCoefficientMeasure ν) (fun n ξ => normalizedRootCount ξ univ n)
      atTop (fun _ => 2/Real.pi))
    {B : ℝ} (hB : 2/Real.pi≤B) :
    Tendsto (fun n => ∫ ξ, min (normalizedRootCount ξ univ n) B ∂iidCoefficientMeasure ν)
      atTop (𝓝 (2/Real.pi)) := by
  let μ := iidCoefficientMeasure ν
  let c := (2:ℝ)/Real.pi
  let f (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ univ n
  let g (n : ℕ) (ξ : ℕ → ℝ) := min (f n ξ) B
  have hc : 0<c := div_pos (by norm_num) Real.pi_pos
  have hB₀ : 0≤B := hc.le.trans hB
  have hG (n : ℕ) : Measurable (g n) := (measurable_normalizedRootCount_univ n).min measurable_const
  have hNorm (n : ℕ) (ξ : ℕ → ℝ) : ‖g n ξ‖≤B := by
    rw [Real.norm_of_nonneg (le_min (normalizedRootCount_nonneg ξ univ n) hB₀)]
    exact min_le_right _ _
  have hui : UnifIntegrable g 1 μ := by
    apply unifIntegrable_of le_rfl (by norm_num : (1:ℝ≥0∞)≠∞) (fun n => (hG n).aestronglyMeasurable)
    intro ε hε
    let C : ℝ≥0 := ⟨B+1,by positivity⟩
    refine ⟨C,fun n => ?_⟩
    have he : {ξ : ℕ → ℝ | C≤‖g n ξ‖₊}=∅ := by
      ext ξ
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro h
      have h' : B+1≤‖g n ξ‖ := h
      linarith only [h',hNorm n ξ]
    rw [he,indicator_empty]
    change eLpNorm (0 : (ℕ → ℝ) → ℝ) 1 μ≤_
    rw [eLpNorm_zero]
    exact zero_le _
  have hConv : TendstoInMeasure μ g atTop (fun _ => c) := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro ε hε
    have ht := (tendstoInMeasure_iff_measureReal_norm.mp hT) ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (fun _ => measureReal_nonneg))
    apply Eventually.of_forall
    intro n
    refine measureReal_mono ?_ (measure_ne_top (iidCoefficientMeasure ν) _)
    intro ξ hξ
    change ε≤‖g n ξ-c‖ at hξ
    change ε≤‖f n ξ-c‖
    refine hξ.trans ?_
    rcases le_total (f n ξ) B with h | h
    · change ‖min (f n ξ) B-c‖≤_
      rw [min_eq_left h]
    · change ‖min (f n ξ) B-c‖≤_
      rw [min_eq_right h,Real.norm_of_nonneg (sub_nonneg.mpr hB),
        Real.norm_of_nonneg (sub_nonneg.mpr (hB.trans h))]
      exact sub_le_sub_right h _
  have hM (n : ℕ) : Integrable (g n) μ :=
    Integrable.of_bound (hG n).aestronglyMeasurable B (Eventually.of_forall (hNorm n))
  have hC : Integrable (fun _ : ℕ → ℝ => c) μ := integrable_const _
  have hL := tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num : (1:ℝ≥0∞)≠∞)
    (fun n => (hM n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hC) hui hConv
  have ht := tendsto_integral_of_L1' (fun _ => c) hC (Eventually.of_forall hM) hL
  have he : (∫ _ξ : ℕ → ℝ,c ∂μ)=c := by rw [integral_const,probReal_univ,one_smul]
  rwa [he] at ht

theorem iidKac_expected_div_log_tendsto_iff_integrated_excess_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hT : TendstoInMeasure (iidCoefficientMeasure ν) (fun n ξ => normalizedRootCount ξ univ n)
      atTop (fun _ => 2/Real.pi))
    {B : ℝ} (hB : 2/Real.pi≤B) :
    Tendsto (fun n => kacExpectedRootCount ν n/Real.log (n:ℝ)) atTop (𝓝 (2/Real.pi)) ↔
      Tendsto (fun n => ∫ ξ, max (normalizedRootCount ξ univ n-B) 0 ∂iidCoefficientMeasure ν)
        atTop (𝓝 0) := by
  let μ := iidCoefficientMeasure ν
  let f (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ univ n
  let t (n : ℕ) := ∫ ξ, min (f n ξ) B ∂μ
  let R (n : ℕ) := ∫ ξ, max (f n ξ-B) 0 ∂μ
  have ht : Tendsto t atTop (𝓝 (2/Real.pi)) := iidKac_capped_normalized_mean_tendsto hT hB
  have he (n : ℕ) : kacExpectedRootCount ν n/Real.log (n:ℝ)=t n+R n := by
    rw [←integral_normalizedRootCount_eq_expected_div_log]
    have hm : Integrable (f n) μ := (integrable_kacRealRootCount (ν:=ν) n).div_const _
    have hi₁ : Integrable (fun ξ => min (f n ξ) B) μ := hm.inf (integrable_const B)
    have hi₂ : Integrable (fun ξ => max (f n ξ-B) 0) μ :=
      (hm.sub (integrable_const B)).sup (integrable_const 0)
    unfold t R
    rw [←integral_add hi₁ hi₂]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ξ
    change f n ξ=min (f n ξ) B+max (f n ξ-B) 0
    rcases le_total (f n ξ) B with h | h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
  constructor
  · intro h
    have hs := h.sub ht
    rw [sub_self] at hs
    exact hs.congr (fun n => by rw [he]; ring)
  · intro h
    change Tendsto R atTop (𝓝 0) at h
    have hS := ht.add h
    rw [add_zero] at hS
    exact hS.congr (fun n => (he n).symm)

end KacLimitSet2611
