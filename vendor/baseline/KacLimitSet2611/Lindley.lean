import KacLimitSet2611.ReciprocalPolynomial

/-! Deterministic reflected-walk identities used in Section 4.1.
Time n means n increments have been processed: our time m+1 is the paper's W_m.
No probabilistic recurrence claim is made here. -/

open Finset
open scoped BigOperators

namespace KacLimitSet2611

/-- Scalar Lindley recursion, with increment a_n = -Z_n. -/
def lindley (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max 0 (lindley a n + a n)

theorem lindley_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ lindley a n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

/-- Bounds on the reflected position are equivalent to bounds on all suffix sums. -/
theorem lindley_le_iff (a : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    lindley a n ≤ c ↔ 0 ≤ c ∧ ∀ k ≤ n, (∑ j ∈ Ico k n, a j) ≤ c := by
  induction n generalizing c with
  | zero => simp [lindley]
  | succ n ih =>
      change max 0 (lindley a n + a n) ≤ c ↔ _
      constructor
      · intro hc
        obtain ⟨hc0, hc1⟩ := max_le_iff.mp hc
        have hprev := (ih (c - a n)).mp (by linarith : lindley a n ≤ c - a n)
        refine ⟨hc0, ?_⟩
        intro k hk
        by_cases hkn : k ≤ n
        · rw [sum_Ico_succ_top hkn]
          have := hprev.2 k hkn
          linarith
        · have hk' : k = n + 1 := by omega
          subst k
          simpa using hc0
      · rintro ⟨hc0, hall⟩
        apply max_le hc0
        have hprev : lindley a n ≤ c - a n := by
          apply (ih (c - a n)).mpr
          constructor
          · have h := hall n (by omega)
            simp only [Nat.Ico_succ_singleton, sum_singleton] at h
            linarith
          · intro k hkn
            have h := hall k (by omega)
            rw [sum_Ico_succ_top hkn] at h
            linarith
        linarith

/-- Maximum of all suffix sums, including the empty suffix with value zero. -/
noncomputable def suffixMaximum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one (fun k => ∑ j ∈ Ico k n, a j)

theorem lindley_eq_suffixMaximum (a : ℕ → ℝ) (n : ℕ) :
    lindley a n = suffixMaximum a n := by
  apply le_antisymm
  · apply (lindley_le_iff a n _).mpr
    constructor
    · have h := le_sup' (fun k => ∑ j ∈ Ico k n, a j) (mem_range.mpr (Nat.lt_succ_self n))
      simpa [suffixMaximum] using h
    · intro k hk
      exact le_sup' (s := range (n + 1)) (fun q => ∑ j ∈ Ico q n, a j)
        (mem_range.mpr (Nat.lt_succ_of_le hk))
  · apply sup'_le
    intro k hk
    exact ((lindley_le_iff a n _).mp le_rfl).2 k (by have := mem_range.mp hk; omega)

theorem lindley_eq_zero_iff (a : ℕ → ℝ) (n : ℕ) :
    lindley a n = 0 ↔ ∀ k ≤ n, (∑ j ∈ Ico k n, a j) ≤ 0 := by
  constructor
  · intro h
    exact ((lindley_le_iff a n 0).mp h.le).2
  · intro h
    exact le_antisymm ((lindley_le_iff a n 0).mpr ⟨le_rfl, h⟩) (lindley_nonneg a n)

theorem reversed_prefix_eq_suffix (a : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    prefixSum (fun j => a (m - j)) k = ∑ j ∈ Ico (m - k) (m + 1), a j := by
  unfold prefixSum
  rw [← Nat.Ico_zero_eq_range]
  simpa only [Nat.add_sub_add_right, Nat.sub_zero] using
    sum_Ico_reflect a 0 (m := k + 1) (n := m) (by omega)

theorem lindley_eq_zero_iff_reversed (a : ℕ → ℝ) (m : ℕ) :
    lindley a (m + 1) = 0 ↔ ∀ k ≤ m, prefixSum (fun j => a (m - j)) k ≤ 0 := by
  rw [lindley_eq_zero_iff]
  constructor
  · intro h k hk
    rw [reversed_prefix_eq_suffix a hk]
    exact h (m - k) (by omega)
  · intro h k hk
    by_cases hkm : k ≤ m
    · have h' := h (m - k) (Nat.sub_le _ _)
      rw [reversed_prefix_eq_suffix a (Nat.sub_le _ _), Nat.sub_sub_self hkm] at h'
      exact h'
    · have hk' : k = m + 1 := by omega
      subst k
      simp

/-- The two coordinates for Z_j=(-u_j-v_j,-u_j+v_j). -/
def pairedLindley (u v : ℕ → ℝ) (n : ℕ) : ℝ × ℝ :=
  (lindley (fun j => u j + v j) n, lindley (fun j => u j - v j) n)

theorem pairedLindley_step (u v : ℕ → ℝ) (n : ℕ) :
    pairedLindley u v (n + 1) =
      (max 0 ((pairedLindley u v n).1 - (-u n - v n)),
       max 0 ((pairedLindley u v n).2 - (-u n + v n))) := by
  simp only [pairedLindley, lindley]
  congr 1 <;> congr 1 <;> ring

theorem pairedLindley_eq_zero_iff (u v : ℕ → ℝ) (m : ℕ) :
    pairedLindley u v (m + 1) = (0, 0) ↔
      ∀ k ≤ m, prefixSum (fun j => u (m - j)) k ≤
        -|prefixSum (fun j => v (m - j)) k| := by
  have hcone (U V : ℝ) : (U + V ≤ 0 ∧ U - V ≤ 0) ↔ U ≤ -|V| := by
    constructor
    · rintro ⟨h1, h2⟩
      have habs : |V| ≤ -U := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · intro h
      have habs : |V| ≤ -U := by linarith
      obtain ⟨h1, h2⟩ := abs_le.mp habs
      constructor <;> linarith
  simp only [pairedLindley, Prod.mk.injEq, lindley_eq_zero_iff_reversed]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    apply (hcone _ _).mp
    constructor
    · simpa [prefixSum, sum_add_distrib] using h1 k hk
    · simpa [prefixSum, sum_sub_distrib] using h2 k hk
  · intro h
    constructor <;> intro k hk
    · simpa [prefixSum, sum_add_distrib] using ((hcone _ _).mpr (h k hk)).1
    · simpa [prefixSum, sum_sub_distrib] using ((hcone _ _).mpr (h k hk)).2

/-- A return of the paired reflected walk supplies the complete finite no-root criterion. -/
theorem kacPolynomial_not_isRoot_of_lindley_return {ξ : ℕ → ℝ} {m : ℕ} {σ : ℝ}
    (hσ : σ ≠ 0) (hne : ∃ j ≤ 2 * m + 1, ξ j ≠ 0)
    (hreturn : pairedLindley (fun j => σ * ξ (2 * j + 1))
      (fun j => σ * ξ (2 * j)) (m + 1) = (0, 0))
    {x : ℝ} (hx : 1 < |x|) : ¬ (kacPolynomial ξ (2 * m + 1)).IsRoot x := by
  apply kacPolynomial_not_isRoot_of_paired_cone hσ hne _ hx
  exact (pairedLindley_eq_zero_iff _ _ m).mp hreturn

end KacLimitSet2611
