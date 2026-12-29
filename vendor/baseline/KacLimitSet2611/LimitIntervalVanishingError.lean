import KacLimitSet2611.RealRootMultiplicity

/-! An error tending to zero preserves the complete limit interval of a
bounded nonnegative sequence. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem hasKacLimitInterval_of_sub_tendsto_zero {f g : ℕ → ℝ} {l u : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hu : u≠0)
    (h : HasKacLimitInterval g l u)
    (ht : Tendsto (fun n => f n-g n) atTop (𝓝 0)) :
    HasKacLimitInterval f l u := by
  have hnonneg {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) : IsBoundedUnder (· ≥ ·) atTop x := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤x n
    exact Eventually.of_forall hx
  have huG := isBoundedUnder_le_of_real_limsup_ne_zero (h.2.1.trans_ne hu)
  have huF : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨B,hB⟩ := huG
    change ∀ᶠ n : ℕ in atTop, g n≤B at hB
    refine ⟨B+1,?_⟩
    change ∀ᶠ n : ℕ in atTop, f n≤B+1
    filter_upwards [hB,ht.eventually (eventually_le_nhds zero_lt_one)] with n hn hs
    linarith only [hn,hs]
  have hsubseq (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : ℝ) :
      Tendsto (f ∘ φ) atTop (𝓝 a) ↔ Tendsto (g ∘ φ) atTop (𝓝 a) := by
    have he := ht.comp hφ.tendsto_atTop
    constructor
    · intro hfφ
      have hh := hfφ.sub he
      rw [sub_zero] at hh
      exact hh.congr (fun n => by dsimp only [Function.comp_apply]; ring)
    · intro hgφ
      have hh := hgφ.add he
      rw [add_zero] at hh
      exact hh.congr (fun n => by dsimp only [Function.comp_apply]; ring)
  have hCL (a : ℝ) : MapClusterPt a atTop f ↔ MapClusterPt a atTop g := by
    constructor
    · intro ha
      obtain ⟨φ,hφ,hφa⟩ := ha.tendsto_subseq
      exact ((hsubseq φ hφ a).mp hφa).mapClusterPt.of_comp hφ.tendsto_atTop
    · intro ha
      obtain ⟨φ,hφ,hφa⟩ := ha.tendsto_subseq
      exact ((hsubseq φ hφ a).mpr hφa).mapClusterPt.of_comp hφ.tendsto_atTop
  have hRange (a : ℝ) : MapClusterPt a atTop g ↔ a∈Icc l u := by
    rw [mapClusterPt_iff_frequently]
    constructor
    · intro ha
      exact (h.2.2.1 a).mp (mapClusterPt_iff_frequently.mpr ha).tendsto_subseq
    · intro ha
      obtain ⟨φ,hφ,hφa⟩ := (h.2.2.1 a).mpr ha
      exact mapClusterPt_iff_frequently.mp (hφa.mapClusterPt.of_comp hφ.tendsto_atTop)
  have hl : liminf f atTop=l := by
    have hC : MapClusterPt (liminf f atTop) atTop f :=
      MapClusterPt.liminf huF.isCoboundedUnder_ge (hnonneg hf)
    have h₁ := ((hRange _).mp ((hCL _).mp hC)).1
    have hG : MapClusterPt l atTop g := by
      rw [←h.1]
      exact MapClusterPt.liminf huG.isCoboundedUnder_ge (hnonneg hg)
    exact le_antisymm (((hCL _).mpr hG).liminf_le (hnonneg hf)) h₁
  have hh : limsup f atTop=u := by
    have hC : MapClusterPt (limsup f atTop) atTop f :=
      MapClusterPt.limsup (hnonneg hf).isCoboundedUnder_le huF
    have h₁ := ((hRange _).mp ((hCL _).mp hC)).2
    have hG : MapClusterPt u atTop g := by
      rw [←h.2.1]
      exact MapClusterPt.limsup (hnonneg hg).isCoboundedUnder_le huG
    exact le_antisymm h₁ (((hCL _).mpr hG).le_limsup huF)
  refine ⟨hl,hh,fun a => ?_,?_⟩
  · rw [←h.2.2.1 a]
    constructor
    · rintro ⟨φ,hφ,hφa⟩
      exact ⟨φ,hφ,(hsubseq φ hφ a).mp hφa⟩
    · rintro ⟨φ,hφ,hφa⟩
      exact ⟨φ,hφ,(hsubseq φ hφ a).mpr hφa⟩
  · ext a
    simp only [mem_iInter]
    rw [←hRange a,←hCL a,mapClusterPt_atTop_iff_forall_mem_closure]
    constructor
    · intro hM N
      exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left N 2))) (hM _ (le_max_right N 2))
    · exact fun hM M _ => hM M

end KacLimitSet2611
