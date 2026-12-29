import KacLimitSet2611.KacLimitIntervalTheorem

/-! Deterministic transformations of a pathwise limit interval by a
convergent normalized centering sequence. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem mapClusterPt_sub_tendsto_iff
    {f m : ℕ → ℝ} {a c : ℝ} (hm : Tendsto m atTop (𝓝 c)) :
    MapClusterPt a atTop (fun n => f n-m n) ↔ MapClusterPt (a+c) atTop f := by
  constructor
  · intro h
    obtain ⟨φ,hφ,hT⟩ := h.tendsto_subseq
    have hp := hT.add (hm.comp hφ.tendsto_atTop)
    have hF : Tendsto (f ∘ φ) atTop (𝓝 (a+c)) :=
      hp.congr (fun n => by simp only [Function.comp_apply,sub_add_cancel])
    exact hF.mapClusterPt.of_comp hφ.tendsto_atTop
  · intro h
    obtain ⟨φ,hφ,hT⟩ := h.tendsto_subseq
    have hp := hT.sub (hm.comp hφ.tendsto_atTop)
    rw [add_sub_cancel_right] at hp
    exact hp.mapClusterPt.of_comp hφ.tendsto_atTop

theorem mapClusterPt_div_tendsto_iff
    {f m : ℕ → ℝ} {a c : ℝ} (hc : c≠0) (hm : Tendsto m atTop (𝓝 c)) :
    MapClusterPt a atTop (fun n => f n/m n) ↔ MapClusterPt (a*c) atTop f := by
  constructor
  · intro h
    obtain ⟨φ,hφ,hT⟩ := h.tendsto_subseq
    have hM := hm.comp hφ.tendsto_atTop
    have hF : Tendsto (f ∘ φ) atTop (𝓝 (a*c)) := by
      apply (hT.mul hM).congr'
      filter_upwards [hM.eventually_ne hc] with n hn
      exact div_mul_cancel₀ _ hn
    exact hF.mapClusterPt.of_comp hφ.tendsto_atTop
  · intro h
    obtain ⟨φ,hφ,hT⟩ := h.tendsto_subseq
    have hp := hT.div (hm.comp hφ.tendsto_atTop) hc
    rw [mul_div_cancel_right₀ _ hc] at hp
    exact hp.mapClusterPt.of_comp hφ.tendsto_atTop

theorem limit_sets_sub_and_div_of_hasKacLimitInterval
    {f m : ℕ → ℝ} {l u c : ℝ} (hf : HasKacLimitInterval f l u)
    (hc : 0<c) (hm : Tendsto m atTop (𝓝 c)) :
    {a | MapClusterPt a atTop (fun n => f n-m n)}=Icc (l-c) (u-c) ∧
    {a | MapClusterPt a atTop (fun n => f n/m n)}=Icc (l/c) (u/c) := by
  have hC (a : ℝ) : MapClusterPt a atTop f ↔ a∈Icc l u := by
    constructor
    · exact fun h => (hf.2.2.1 a).mp h.tendsto_subseq
    · intro h
      obtain ⟨φ,hφ,ht⟩ := (hf.2.2.1 a).mpr h
      exact ht.mapClusterPt.of_comp hφ.tendsto_atTop
  constructor
  · ext a
    change MapClusterPt a atTop (fun n => f n-m n) ↔ _
    rw [mapClusterPt_sub_tendsto_iff hm,hC]
    simp only [mem_Icc,sub_le_iff_le_add,le_sub_iff_add_le]
  · ext a
    change MapClusterPt a atTop (fun n => f n/m n) ↔ _
    rw [mapClusterPt_div_tendsto_iff hc.ne' hm,hC]
    simp only [mem_Icc,div_le_iff₀ hc,le_div_iff₀ hc]

private theorem tendsto_div_atTop_of_tendsto_pos_of_tendsto_zero
    {f g : ℕ → ℝ} {a : ℝ} (ha : 0<a) (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop,0<g n) :
    Tendsto (fun n => f n/g n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro A
  let D := max A 1
  have hd : 0<D := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hf.eventually (eventually_gt_nhds (show a/2<a by linarith)),
    hg.eventually (eventually_lt_nhds (show 0<(a/2)/D by positivity)),hpos] with n h₁ h₂ h₃
  apply (le_max_left A 1).trans
  have hG := (lt_div_iff₀ hd).mp h₂
  exact (le_div_iff₀ h₃).mpr (by nlinarith only [hG,h₁])

theorem deviations_of_sublog_scale_of_hasKacLimitInterval
    {f m r : ℕ → ℝ} {l u c : ℝ} (hf : HasKacLimitInterval f l u)
    (hl : l<c) (hu : c<u) (hm : Tendsto m atTop (𝓝 c))
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ᶠ n in atTop,0<r n) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (f (φ n)-m (φ n))/r (φ n)) atTop atBot) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (f (φ n)-m (φ n))/r (φ n)) atTop atTop) := by
  obtain ⟨φ,hφ,hF⟩ := (hf.2.2.1 l).mpr ⟨le_rfl,hl.le.trans hu.le⟩
  obtain ⟨ψ,hψ,hG⟩ := (hf.2.2.1 u).mpr ⟨hl.le.trans hu.le,le_rfl⟩
  constructor
  · refine ⟨φ,hφ,?_⟩
    have ht := tendsto_div_atTop_of_tendsto_pos_of_tendsto_zero (sub_pos.mpr hl)
      ((hm.comp hφ.tendsto_atTop).sub hF) (hr.comp hφ.tendsto_atTop)
      (hφ.tendsto_atTop.eventually hp)
    apply (tendsto_neg_atTop_atBot.comp ht).congr
    intro n
    simp only [Function.comp_apply,←neg_div,neg_sub]
  · exact ⟨ψ,hψ,tendsto_div_atTop_of_tendsto_pos_of_tendsto_zero (sub_pos.mpr hu)
      (hG.sub (hm.comp hψ.tendsto_atTop)) (hr.comp hψ.tendsto_atTop)
      (hψ.tendsto_atTop.eventually hp)⟩

end KacLimitSet2611
