import KacFiniteMomentLimitSet.PaperStatements

set_option autoImplicit false

/-! Section 4.4 uses a dense countable family of target limits and closedness,
rather than an assertion about consecutive-degree increments. -/

open Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem mem_closure_rational_open_interval {l u a : ℝ} (hlu : l < u)
    (ha : a ∈ Icc l u) :
    a ∈ closure {b : ℝ | ∃ q : ℚ, b = (q : ℝ) ∧ l < (q : ℝ) ∧ (q : ℝ) < u} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hlo : max l (a - ε) < u := max_lt_iff.mpr ⟨hlu, by linarith [ha.2]⟩
  have hhi : max l (a - ε) < a + ε := max_lt_iff.mpr
    ⟨by linarith [ha.1], by linarith⟩
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (lt_min hlo hhi)
  refine ⟨(q : ℝ), ⟨q, rfl, (le_max_left _ _).trans_lt hq₀,
    hq₁.trans_le (min_le_left _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hleft := (le_max_right _ _).trans_lt hq₀
  have hright := hq₁.trans_le (min_le_right _ _)
  constructor <;> linarith

theorem hasInterval_of_cluster_iff {x : ℕ → ℝ} {l u : ℝ}
    (hlo : IsBoundedUnder (· ≥ ·) atTop x)
    (hhi : IsBoundedUnder (· ≤ ·) atTop x)
    (hlu : l ≤ u)
    (hC : ∀ a : ℝ, MapClusterPt a atTop x ↔ a ∈ Icc l u) :
    KacLimitSet2611.HasKacLimitInterval x l u := by
  have hInf := MapClusterPt.liminf hhi.isCoboundedUnder_ge hlo
  have hSup := MapClusterPt.limsup hlo.isCoboundedUnder_le hhi
  have hl : liminf x atTop = l := le_antisymm
    (((hC l).mpr ⟨le_rfl, hlu⟩).liminf_le hlo) ((hC _).mp hInf).1
  have hu : limsup x atTop = u := le_antisymm ((hC _).mp hSup).2
    (((hC u).mpr ⟨hlu, le_rfl⟩).le_limsup hhi)
  refine ⟨hl, hu, fun a => ?_, ?_⟩
  · constructor
    · rintro ⟨φ, hφ, hφa⟩
      exact (hC a).mp (hφa.mapClusterPt.of_comp hφ.tendsto_atTop)
    · intro ha
      exact ((hC a).mpr ha).tendsto_subseq
  · ext a
    simp only [mem_iInter]
    rw [← hC a, mapClusterPt_atTop_iff_forall_mem_closure]
    constructor
    · intro hM N
      exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left N 2)))
        (hM (max N 2) (le_max_right N 2))
    · exact fun hM M _ => hM M

theorem cluster_iff_interval_of_rational_targets {x : ℕ → ℝ} {l u : ℝ}
    (hlu : l < u)
    (hlo : ∀ n, l ≤ x n)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x n ≤ u + ε)
    (hRat : ∀ q : ℚ, l < (q : ℝ) → (q : ℝ) < u → MapClusterPt (q : ℝ) atTop x)
    (a : ℝ) : MapClusterPt a atTop x ↔ a ∈ Icc l u := by
  constructor
  · intro ha
    obtain ⟨φ, hφ, ht⟩ := ha.tendsto_subseq
    refine ⟨ge_of_tendsto ht (Eventually.of_forall (fun k => hlo (φ k))), ?_⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    exact le_of_tendsto ht (hφ.tendsto_atTop.eventually (hupper ε hε))
  · intro ha
    have hsubset : {b : ℝ | ∃ q : ℚ, b = (q : ℝ) ∧ l < (q : ℝ) ∧ (q : ℝ) < u} ⊆
        {b : ℝ | MapClusterPt b atTop x} := by
      rintro b ⟨q, rfl, hq₀, hq₁⟩
      exact hRat q hq₀ hq₁
    exact (closure_minimal hsubset isClosed_setOf_clusterPt)
      (mem_closure_rational_open_interval hlu ha)

theorem hasInterval_of_rational_targets {x : ℕ → ℝ} {l u : ℝ}
    (hlu : l < u)
    (hlo : ∀ n, l ≤ x n)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x n ≤ u + ε)
    (hRat : ∀ q : ℚ, l < (q : ℝ) → (q : ℝ) < u → MapClusterPt (q : ℝ) atTop x) :
    KacLimitSet2611.HasKacLimitInterval x l u := by
  have hLo : IsBoundedUnder (· ≥ ·) atTop x := by
    refine ⟨l, ?_⟩
    change ∀ᶠ n in atTop, l ≤ x n
    exact Eventually.of_forall hlo
  have hHi : IsBoundedUnder (· ≤ ·) atTop x := by
    refine ⟨u + 1, ?_⟩
    change ∀ᶠ n in atTop, x n ≤ u + 1
    exact hupper 1 zero_lt_one
  exact hasInterval_of_cluster_iff hLo hHi hlu.le
    (cluster_iff_interval_of_rational_targets hlu hlo hupper hRat)

end KacFiniteMomentLimitSet
