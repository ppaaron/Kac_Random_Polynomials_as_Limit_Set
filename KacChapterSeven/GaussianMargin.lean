import KacChapterSeven.GaussianMesh

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem positive_margin {h p : ℝ} (hp : p < (pairLaw h).real (pairOpen 0)) :
    ∃ a > (0:ℝ), p < (pairLaw h).real (pairOpen a) := by
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  let S (n : ℕ) := pairOpen (e n)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Monotone S := by
    intro n m hnm z hz
    have hle : e m ≤ e n := by unfold e; gcongr
    exact ⟨hz.1,hle.trans_lt hz.2.1,hle.trans_lt hz.2.2⟩
  have hu : (⋃ n, S n) = pairOpen 0 := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨hn.1,(he n).trans hn.2.1,(he n).trans hn.2.2⟩
    · intro hz
      obtain ⟨n,h₁,h₂⟩ := ((hlim.eventually (gt_mem_nhds hz.2.1)).and
        (hlim.eventually (gt_mem_nhds hz.2.2))).exists
      exact ⟨n,hz.1,h₁,h₂⟩
  have ht := tendsto_measure_iUnion_atTop (μ := pairLaw h) hm
  rw [hu] at ht
  obtain ⟨n,hn⟩ := (((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht).eventually
    (lt_mem_nhds hp)).exists
  exact ⟨e n,he n,hn⟩

theorem mesh_transfer {c : ℝ} (hc : 0 < c) (hc' : c < 1/π) :
    ∃ h > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ ν : Measure PairPlane,
      IsProbabilityMeasure ν → charClose ν (pairLaw h) δ → c*h < ν.real (pairOpen a) := by
  obtain ⟨m,hm⟩ := (grid_limit.eventually (lt_mem_nhds hc')).exists
  let h := gaussianGridStep 0 1 m
  have hh : 0 < h := by simp [h,gaussianGridStep]; positivity
  have hv : c*h < (pairLaw h).real (pairOpen 0) := by
    change c < ((m:ℝ)+1) * (pairLaw h).real (pairOpen 0) at hm
    rw [mul_comm] at hm
    rw [show h = 1/((m:ℝ)+1) by simp [h,gaussianGridStep], ← mul_div_assoc, mul_one,
      div_lt_iff₀ (by positivity)]
    simpa only [h,gaussianGridStep,sub_zero] using hm
  obtain ⟨a,ha,hl⟩ := positive_margin hv
  exact ⟨h,hh,a,ha,open_transfer (isOpen_pairOpen _) (mul_pos hc hh).le hl⟩

end KacChapterSeven
