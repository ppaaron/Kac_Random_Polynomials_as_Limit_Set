import KacLimitSet2611.SequenceLimitSet

/-! Deterministic Lemma A.5 of 2611.16157v1: bounded-gap sampling preserves
all finite subsequential limits when consecutive differences tend to zero. -/

open Filter Set
open scoped Topology

namespace KacLimitSet2611

/-- Telescoping bound over a finite interval lying in a controlled tail. -/
theorem abs_shift_sub_le {x : ℕ → ℝ} {N n : ℕ} {δ : ℝ}
    (hn : N ≤ n) (hstep : ∀ j ≥ N, |x (j + 1) - x j| ≤ δ) (d : ℕ) :
    |x (n + d) - x n| ≤ (d : ℝ) * δ := by
  induction d with
  | zero => simp
  | succ d ih =>
      calc
        |x (n + (d + 1)) - x n| ≤
            |x (n + d + 1) - x (n + d)| + |x (n + d) - x n| := by
          simpa [Nat.add_assoc] using abs_sub_le (x (n + d + 1)) (x (n + d)) (x n)
        _ ≤ δ + (d : ℝ) * δ := add_le_add (hstep (n + d) (by omega)) ih
        _ = ((d + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- The first sampled index to the right of n is within the gap bound. -/
theorem exists_sample_between {φ : ℕ → ℕ} (hφ : StrictMono φ) {D n : ℕ}
    (hgap : ∀ k, φ (k + 1) ≤ φ k + D) (hn : φ 0 ≤ n) :
    ∃ k, n ≤ φ k ∧ φ k ≤ n + D := by
  have hex : ∃ k, n ≤ φ k := ⟨n, hφ.id_le n⟩
  let k := Nat.find hex
  have hk : n ≤ φ k := Nat.find_spec hex
  refine ⟨k, hk, ?_⟩
  by_cases hk0 : k = 0
  · rw [hk0]
    omega
  · have hprev : φ (k - 1) < n := by
      exact lt_of_not_ge (Nat.find_min hex (by dsimp [k] at hk0 ⊢; omega))
    have hgap' := hgap (k - 1)
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at hgap'
    omega

/-- Bounded-gap sampling preserves every finite cluster point, without requiring
the entire sequence to be bounded. -/
theorem mapClusterPt_boundedGap_iff {x : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {D : ℕ} (hgap : ∀ k, φ (k + 1) ≤ φ k + D)
    (hstep : Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0)) (c : ℝ) :
    MapClusterPt c atTop (x ∘ φ) ↔ MapClusterPt c atTop x := by
  constructor
  · exact fun hc => hc.of_comp hφ.tendsto_atTop
  · intro hc
    apply mapClusterPt_iff_frequently.mpr
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    let δ : ℝ := (ε / 2) / ((D : ℝ) + 1)
    have hden : 0 < (D : ℝ) + 1 := by positivity
    have hδ : 0 < δ := div_pos (half_pos hε) hden
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hstep.eventually (eventually_lt_nhds hδ))
    have hnear : ∃ᶠ n in atTop, x n ∈ Metric.ball c (ε / 2) :=
      hc.frequently (Metric.ball_mem_nhds c (half_pos hε))
    apply frequently_atTop.mpr
    intro M
    obtain ⟨n, hn, hnc⟩ := frequently_atTop.mp hnear (max N (φ M))
    have hNn : N ≤ n := le_trans (le_max_left _ _) hn
    have hMn : φ M ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨k, hnk, hkn⟩ := exists_sample_between hφ hgap
      (le_trans (hφ.monotone (Nat.zero_le M)) hMn)
    have hMk : M ≤ k := hφ.le_iff_le.mp (hMn.trans hnk)
    have hshift : |x (φ k) - x n| ≤ (ε / 2) := by
      have hd : φ k - n ≤ D := by omega
      have hb := abs_shift_sub_le hNn (fun j hj => (hN j hj).le) (φ k - n)
      rw [Nat.add_sub_of_le hnk] at hb
      calc
        |x (φ k) - x n| ≤ ((φ k - n : ℕ) : ℝ) * δ := hb
        _ ≤ (D : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hδ.le
        _ ≤ ((D : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε / 2 := by dsimp [δ]; field_simp
    refine ⟨k, hMk, hball ?_⟩
    change dist (x (φ k)) c < ε
    have hnc' : |x n - c| < ε / 2 := by simpa [Real.dist_eq] using hnc
    rw [Real.dist_eq]
    have habs := abs_sub_le (x (φ k)) (x n) c
    linarith

/-- Explicit strictly increasing subsubsequence certificates on both sides of A.5. -/
theorem subsequence_limits_boundedGap_iff {x : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {D : ℕ} (hgap : ∀ k, φ (k + 1) ≤ φ k + D)
    (hstep : Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0)) (c : ℝ) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto ((x ∘ φ) ∘ ψ) atTop (𝓝 c)) ↔
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 c)) := by
  constructor
  · rintro ⟨ψ, hψ, hlim⟩
    exact ⟨φ ∘ ψ, hφ.comp hψ, hlim⟩
  · rintro ⟨ψ, hψ, hlim⟩
    have hc : MapClusterPt c atTop x := hlim.mapClusterPt.of_comp hψ.tendsto_atTop
    exact ((mapClusterPt_boundedGap_iff hφ hgap hstep c).mpr hc).tendsto_subseq

end KacLimitSet2611
