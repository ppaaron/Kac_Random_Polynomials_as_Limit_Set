import Mathlib

/-!
# Deterministic limit-set bridge

This module proves the deterministic content of Lemma A.4 of the supplied
2611.16157v1 manuscript. It makes no assertion about random-polynomial counts.
The real-valued liminf/limsup theorem includes eventual upper and lower bounds
to avoid the default-value behavior of conditionally complete lattices.
-/

open Filter Set
open scoped Topology

namespace KacLimitSet2611

/-- A finite upward crossing contains a pair of consecutive terms straddling the level. -/
theorem exists_upcrossing {x : ℕ → ℝ} {c : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hm : x m < c) (hn : c ≤ x n) :
    ∃ j, m ≤ j ∧ j < n ∧ x j < c ∧ c ≤ x (j + 1) := by
  induction n generalizing m with
  | zero =>
      have hm0 : m = 0 := by omega
      subst m
      linarith
  | succ n ih =>
      by_cases hmn' : m ≤ n
      · by_cases hn' : c ≤ x n
        · obtain ⟨j, hmj, hjn, hj, hj'⟩ := ih hmn' hm hn'
          exact ⟨j, hmj, by omega, hj, hj'⟩
        · exact ⟨n, hmn', Nat.lt_succ_self _, lt_of_not_ge hn', hn⟩
      · have hm' : m = n + 1 := by omega
        subst m
        linarith

/-- Arbitrarily late visits on both sides of a level, with vanishing increments,
force that level to be a cluster point. No boundedness assumption is required. -/
theorem mapClusterPt_of_frequent_crossings {x : ℕ → ℝ} {c : ℝ}
    (hstep : Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0))
    (hbelow : ∃ᶠ n in atTop, x n < c)
    (habove : ∃ᶠ n in atTop, c < x n) :
    MapClusterPt c atTop x := by
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hev : ∀ᶠ n in atTop, |x (n + 1) - x n| < ε :=
    hstep.eventually (eventually_lt_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  apply frequently_atTop.mpr
  intro M
  obtain ⟨m, hmm, hm⟩ := frequently_atTop.mp hbelow (max M N)
  obtain ⟨n, hmn, hn⟩ := frequently_atTop.mp habove m
  obtain ⟨j, hmj, _, hj, hj'⟩ := exists_upcrossing hmn hm hn.le
  have hNj : N ≤ j := le_trans (le_trans (le_max_right M N) hmm) hmj
  have hMj : M ≤ j := le_trans (le_trans (le_max_left M N) hmm) hmj
  refine ⟨j + 1, by omega, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj')]
  have hdiff := (le_abs_self (x (j + 1) - x j)).trans_lt (hN j hNj)
  linarith

/-- The set of subsequential limits of an eventually bounded real sequence with
vanishing consecutive increments is precisely the interval from liminf to limsup. -/
theorem mapClusterPt_iff_mem_Icc {x : ℕ → ℝ}
    (hlo : IsBoundedUnder (· ≥ ·) atTop x)
    (hhi : IsBoundedUnder (· ≤ ·) atTop x)
    (hstep : Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0))
    (c : ℝ) :
    MapClusterPt c atTop x ↔ c ∈ Icc (liminf x atTop) (limsup x atTop) := by
  constructor
  · intro hc
    exact ⟨hc.liminf_le hlo, hc.le_limsup hhi⟩
  · rintro ⟨hleft, hright⟩
    by_cases hceq : c = liminf x atTop
    · subst c
      exact MapClusterPt.liminf hhi.isCoboundedUnder_ge hlo
    by_cases hceq' : c = limsup x atTop
    · subst c
      exact MapClusterPt.limsup hlo.isCoboundedUnder_le hhi
    exact mapClusterPt_of_frequent_crossings hstep
      (frequently_lt_of_liminf_lt hhi.isCoboundedUnder_ge (lt_of_le_of_ne hleft (Ne.symm hceq)))
      (frequently_lt_of_lt_limsup hlo.isCoboundedUnder_le (lt_of_le_of_ne hright hceq'))

/-- Explicit strictly increasing subsequence certificate for every target in the interval. -/
theorem exists_subsequence_tendsto_iff {x : ℕ → ℝ}
    (hlo : IsBoundedUnder (· ≥ ·) atTop x)
    (hhi : IsBoundedUnder (· ≤ ·) atTop x)
    (hstep : Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0))
    (c : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 c)) ↔
      c ∈ Icc (liminf x atTop) (limsup x atTop) := by
  constructor
  · rintro ⟨φ, hφ, hxφ⟩
    exact (mapClusterPt_iff_mem_Icc hlo hhi hstep c).mp
      (hxφ.mapClusterPt.of_comp hφ.tendsto_atTop)
  · intro hc
    exact ((mapClusterPt_iff_mem_Icc hlo hhi hstep c).mpr hc).tendsto_subseq

/-- Tail-closure formulation of the limit set, matching Theorem 1.2(3). -/
theorem tail_closure_inter_eq_Icc {x : ℕ → ℝ}
    (hlo : IsBoundedUnder (· ≥ ·) atTop x)
    (hhi : IsBoundedUnder (· ≤ ·) atTop x)
    (hstep : Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0)) :
    (⋂ M : ℕ, closure (x '' Ici M)) = Icc (liminf x atTop) (limsup x atTop) := by
  ext c
  rw [mem_iInter, ← mapClusterPt_atTop_iff_forall_mem_closure,
    mapClusterPt_iff_mem_Icc hlo hhi hstep]

end KacLimitSet2611
