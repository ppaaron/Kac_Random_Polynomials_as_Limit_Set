import KacFiniteMomentLimitSet.DenseLimitSet
import KacLimitSet2611.LimitIntervalVanishingError

set_option autoImplicit false

/-! Translating the exterior interval by the inner strong-law limit.
This argument does not assume finite-moment consecutive-degree control. -/

open Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem cluster_add_constant_iff (x : ℕ → ℝ) (c a : ℝ) :
    MapClusterPt a atTop (fun n => c + x n) ↔ MapClusterPt (a - c) atTop x := by
  constructor
  · intro h
    obtain ⟨φ, hφ, ht⟩ := h.tendsto_subseq
    refine (show Tendsto (x ∘ φ) atTop (𝓝 (a - c)) from ?_).mapClusterPt.of_comp hφ.tendsto_atTop
    exact (ht.sub_const c).congr (fun n => by dsimp only [Function.comp_apply]; ring)
  · intro h
    obtain ⟨φ, hφ, ht⟩ := h.tendsto_subseq
    have hh := ht.const_add c
    rw [add_sub_cancel] at hh
    exact hh.mapClusterPt.of_comp hφ.tendsto_atTop

theorem interval_add_constant {x : ℕ → ℝ} {l u : ℝ}
    (h : KacLimitSet2611.HasKacLimitInterval x l u)
    (hx : ∀ n, 0 ≤ x n) (hu : u ≠ 0) (hlu : l ≤ u) (c : ℝ) :
    KacLimitSet2611.HasKacLimitInterval (fun n => c + x n) (c + l) (c + u) := by
  have hhi := KacLimitSet2611.isBoundedUnder_le_of_real_limsup_ne_zero (h.2.1.trans_ne hu)
  obtain ⟨B, hB⟩ := hhi
  change ∀ᶠ n in atTop, x n ≤ B at hB
  have hCL (a : ℝ) : MapClusterPt a atTop x ↔ a ∈ Icc l u := by
    constructor
    · exact fun ha => (h.2.2.1 a).mp ha.tendsto_subseq
    · rintro ha
      obtain ⟨φ, hφ, ht⟩ := (h.2.2.1 a).mpr ha
      exact ht.mapClusterPt.of_comp hφ.tendsto_atTop
  have hLo : IsBoundedUnder (· ≥ ·) atTop (fun n => c + x n) := by
    refine ⟨c, ?_⟩
    change ∀ᶠ n in atTop, c ≤ c + x n
    exact Eventually.of_forall (fun n => by linarith [hx n])
  have hHi : IsBoundedUnder (· ≤ ·) atTop (fun n => c + x n) := by
    refine ⟨c + B, ?_⟩
    change ∀ᶠ n in atTop, c + x n ≤ c + B
    exact hB.mono (fun n hn => by linarith)
  apply hasInterval_of_cluster_iff hLo hHi (show c + l ≤ c + u by linarith)
  intro a
  rw [cluster_add_constant_iff, hCL]
  simp only [mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem wholeLine_of_exterior_and_inner {ξ : ℕ → ℝ}
    (hExt : ExteriorConclusion ξ)
    (hInner : Tendsto (KacLimitSet2611.normalizedRootCount ξ (Icc (-1) 1)) atTop (𝓝 C1)) :
    WholeLineConclusion ξ := by
  let x := KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|}
  have hx : ∀ n, 0 ≤ x n := KacLimitSet2611.normalizedRootCount_nonneg ξ _
  have hShift : KacLimitSet2611.HasKacLimitInterval (fun n => C1 + x n) C1 C2 := by
    simpa only [add_zero] using interval_add_constant hExt hx Cstar_pos.ne' Cstar_pos.le C1
  have hError : Tendsto
      (fun n => KacLimitSet2611.normalizedRootCount ξ univ n - (C1 + x n))
      atTop (𝓝 0) := by
    have h := hInner.sub_const C1
    rw [sub_self] at h
    apply h.congr
    intro n
    rw [KacLimitSet2611.normalizedRootCount_inner_add_exterior]
    dsimp [x]
    ring
  exact KacLimitSet2611.hasKacLimitInterval_of_sub_tendsto_zero
    (KacLimitSet2611.normalizedRootCount_nonneg ξ univ)
    (fun n => add_nonneg C1_pos.le (hx n))
    (show C2 ≠ 0 by dsimp [C2]; exact (add_pos C1_pos Cstar_pos).ne') hShift hError

end KacFiniteMomentLimitSet
