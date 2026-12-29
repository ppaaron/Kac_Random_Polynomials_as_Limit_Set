import KacChapterSeven.ScoreGain

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

theorem conditional_window {c ε δ : ℝ} (hc : d < c) (hcost : fraction*kacRate c < 1)
    (he : 0 < ε) (hd : 0 < δ) (m : ℝ) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ ν : Measure ℝ, ∀ [IsProbabilityMeasure ν],
      BoundedUnit (logHorizon (padIndex K)) ν →
      ∃ μ : Measure BackSample, IsProbabilityMeasure μ ∧
        MeasurePreserving backPath μ (iidCoefficientMeasure ν) ∧
        ∃ F : Set BackSample, MeasurableSet F ∧ μ.real F ≤ δ ∧
        ∀ p ∉ F, ∀ a b, Ambient K (2*K) m a b (backPath p) →
          0.00000008 ≤ restorations.real
            {z | restored w m (rawBackground a b (backPath p)) z ∈ upWindow K c ε} := by
  obtain ⟨q,r,u,v,t,hq,hqr,hr,hr',hu,huv,hv,ht,hl⟩ := choose_gain c he
  have hf : fraction < 1 := by norm_num [fraction]
  have hq₀ : 0 < q := by linarith
  filter_upwards [selected_degree_with_recovery hc hcost hq (hqr.trans hr') hqr (hr'.trans hf)
    ht hd, gain_comparison hq₀ ht hl,simultaneous_marks hr hr' hu huv hv m,
    grid_roots hq₀ (hqr.trans (hr'.trans hu)) (hqr.trans (hr'.trans hf))]
    with K h hgain hs hg w hw ν _ hν
  obtain ⟨μ,hμ,hx,F,hF,hp,hd'⟩ := h ν hν
  refine ⟨μ,hμ,hx,F,hF,hp,?_⟩
  intro p hpf a b ha
  obtain ⟨n,hn,hn',hbg,hguard,hlow⟩ := hd' p hpf
  have hX : Ambient K n m a b (backPath p) :=
    ⟨ha.1,ha.2.1,ha.2.2.1,fun i hi => ha.2.2.2 i (hi.trans hn'.le)⟩
  apply (hs w hw n hn hn' _ _ _ _ _ hX hbg hguard).trans
  refine measureReal_mono ?_
  rintro z ⟨ham,hfull⟩
  let Z := scaledMarks w m a (rawBackground a b (backPath p)) z
  refine ⟨n,by exact_mod_cast hn,by exact_mod_cast hn',?_⟩
  have hscore : 0.0019982*gridSize u v K < totalScore (gridY u K) (gridSize u v K) n Z := ham
  have hroot := hg n hn hn' (gridSize u v K) Z hfull.1
  rw [← scaledMarks_roots (zero_lt_one.trans_le ha.1) hfull.1]
  exact (hgain n hn hn').trans ((add_le_add (hlow Z hfull) hscore.le).trans hroot)

end KacChapterSeven
