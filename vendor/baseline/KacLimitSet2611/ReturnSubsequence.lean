import KacLimitSet2611.Lindley

/-! Pathwise extraction from recurrent return times. Recurrence itself is an
explicit hypothesis, and the degree parameter is a nominal index throughout. -/

open Filter Finset
open scoped Topology

namespace KacLimitSet2611

theorem kacPolynomial_coeff (ξ : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n) :
    (kacPolynomial ξ n).coeff j = ξ j := by
  classical
  simp [kacPolynomial, Polynomial.finset_sum_coeff,
    mem_range.mpr (Nat.lt_succ_of_le hj)]

theorem kacPolynomial_ne_zero {ξ : ℕ → ℝ} {n : ℕ}
    (hne : ∃ j ≤ n, ξ j ≠ 0) : kacPolynomial ξ n ≠ 0 := by
  obtain ⟨j, hj, hξ⟩ := hne
  intro h
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff j) h
  dsimp only at hc
  rw [kacPolynomial_coeff ξ hj, Polynomial.coeff_zero] at hc
  exact hξ hc

theorem eventually_kacPolynomial_ne_zero {ξ : ℕ → ℝ} (hne : ∃ j, ξ j ≠ 0) :
    ∀ᶠ n in atTop, kacPolynomial ξ n ≠ 0 := by
  obtain ⟨j, hj⟩ := hne
  filter_upwards [eventually_ge_atTop j] with n hn
  exact kacPolynomial_ne_zero ⟨j, hn, hj⟩

/-- Select only sufficiently late returns so every selected coefficient block is nonzero. -/
theorem exists_lindley_return_subsequence {ξ : ℕ → ℝ} {σ : ℝ}
    (hσ : σ ≠ 0) (hne : ∃ j, ξ j ≠ 0)
    (hrec : ∃ᶠ m in atTop, pairedLindley (fun j => σ * ξ (2 * j + 1))
      (fun j => σ * ξ (2 * j)) (m + 1) = (0, 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      pairedLindley (fun j => σ * ξ (2 * j + 1))
        (fun j => σ * ξ (2 * j)) (φ k + 1) = (0, 0) ∧
      kacPolynomial ξ (2 * φ k + 1) ≠ 0 ∧
      ∀ x : ℝ, 1 < |x| → ¬ (kacPolynomial ξ (2 * φ k + 1)).IsRoot x := by
  obtain ⟨j, hj⟩ := hne
  obtain ⟨φ, hφ, hφret⟩ := extraction_of_frequently_atTop
    (hrec.and_eventually (eventually_ge_atTop j))
  refine ⟨φ, hφ, ?_⟩
  intro k
  obtain ⟨hret, hlarge⟩ := hφret k
  have hblock : ∃ i ≤ 2 * φ k + 1, ξ i ≠ 0 := ⟨j, by omega, hj⟩
  exact ⟨hret, kacPolynomial_ne_zero hblock,
    fun x hx => kacPolynomial_not_isRoot_of_lindley_return hσ hblock hret hx⟩

/-- Strictly increasing odd nominal degrees with no exterior roots. -/
theorem exists_odd_no_exterior_root_subsequence {ξ : ℕ → ℝ} {σ : ℝ}
    (hσ : σ ≠ 0) (hne : ∃ j, ξ j ≠ 0)
    (hrec : ∃ᶠ m in atTop, pairedLindley (fun j => σ * ξ (2 * j + 1))
      (fun j => σ * ξ (2 * j)) (m + 1) = (0, 0)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ k, Odd (ν k) ∧ kacPolynomial ξ (ν k) ≠ 0 ∧
      ∀ x : ℝ, 1 < |x| → ¬ (kacPolynomial ξ (ν k)).IsRoot x := by
  obtain ⟨φ, hφ, hprops⟩ := exists_lindley_return_subsequence hσ hne hrec
  refine ⟨fun k => 2 * φ k + 1, ?_, ?_⟩
  · intro i j hij
    change 2 * φ i + 1 < 2 * φ j + 1
    have := hφ hij
    omega
  · intro k
    exact ⟨(show Odd (2 * φ k + 1) from ⟨φ k, by omega⟩), (hprops k).2⟩

end KacLimitSet2611
