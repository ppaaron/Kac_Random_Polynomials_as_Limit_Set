import KacFiniteMomentLimitSet.SparseFixedGridCover

set_option autoImplicit false

open Set

namespace KacFiniteMomentLimitSet

noncomputable def sparseTransitionGridConstant (k : ℕ) (c₀ L d : ℝ) : ℝ :=
  (4 * (k : ℝ) ^ 2 + 1) * (((128 * (k : ℝ) + 2 * d) / L + 2) + 256 * (k : ℝ) * c₀ / L)

theorem sparseTransitionGridConstant_pos (k : ℕ) {c₀ L d : ℝ}
    (hc₀ : 0 < c₀) (hL : 0 < L) (hd : 0 ≤ d) : 0 < sparseTransitionGridConstant k c₀ L d := by
  unfold sparseTransitionGridConstant
  positivity

theorem sparse_transition_sublinear_grid_cover {k N : ℕ} (hk : 0 < k)
    (c : Fin k → ℝ) (n : Fin k → ℕ) {a L c₀ κ d T : ℝ}
    (ha : 2 ≤ a) (hL : 0 < L) (hc₀ : 0 < c₀) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    ∃ B : Finset (Fin N), (B.card : ℝ) ≤ sparseTransitionGridConstant k c₀ L d * (1 + T ^ κ) ∧
      ∀ i : Fin N, i ∉ B →
        (∀ t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L + d),
          |sparseTanhProfile c n t| < Real.exp (-2 * c₀ * T ^ κ)) ∨
        (∀ t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L + d),
          Real.exp (2 * c₀ * T ^ κ) < |sparseTanhProfile c n t|) := by
  have hU : 0 ≤ T ^ κ := Real.rpow_nonneg hT κ
  have hr : 0 ≤ 2 * c₀ * T ^ κ := by positivity
  obtain ⟨B, hB, hOff⟩ := sparse_transition_fixed_grid_cover hk c n ha hL hr hd
  refine ⟨B, hB.trans ?_, ?_⟩
  · let K : ℝ := 4 * (k : ℝ) ^ 2 + 1
    let A : ℝ := (128 * (k : ℝ) + 2 * d) / L + 2
    let Q : ℝ := 256 * (k : ℝ) * c₀ / L
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hNormalize : ((128 * (k : ℝ) * (1 + 2 * c₀ * T ^ κ) + 2 * d) / L + 2) = A + Q * T ^ κ := by
      dsimp only [A, Q]
      ring
    rw [hNormalize]
    change K * (A + Q * T ^ κ) ≤ K * (A + Q) * (1 + T ^ κ)
    have hDiff : K * (A + Q) * (1 + T ^ κ) - K * (A + Q * T ^ κ) = K * (Q + A * T ^ κ) := by ring
    have hNonneg := mul_nonneg hK (add_nonneg hQ (mul_nonneg hA hU))
    linarith only [hDiff, hNonneg]
  · intro i hi
    simpa only [neg_mul] using hOff i hi

end KacFiniteMomentLimitSet
