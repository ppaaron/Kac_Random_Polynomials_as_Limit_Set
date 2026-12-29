import KacFiniteMomentLimitSet.SeparatedLogJetInverse

set_option autoImplicit false

open Finset Matrix KacLimitSet2611
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

noncomputable def weightedLogJetBlock {d : ℕ} (t : ℝ) (q₀ : ℕ) (v : Fin d → ℕ)
    (s w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => w j * kacLogDerivativeWeight t (q₀ + i.val) (v j) / s i)

theorem weightedLogJetBlock_eq_mul_diagonal {d : ℕ} (t : ℝ) (q₀ : ℕ) (v : Fin d → ℕ)
    (s w : Fin d → ℝ) :
    weightedLogJetBlock t q₀ v s w = kacLogJetBlock t q₀ v s * Matrix.diagonal w := by
  ext i j
  simp only [weightedLogJetBlock, Matrix.of_apply, Matrix.mul_diagonal, kacLogJetBlock]
  ring

theorem weightedLogJetBlock_transpose_mulVec {d : ℕ} (t : ℝ) (q₀ : ℕ) (v : Fin d → ℕ)
    (s w u : Fin d → ℝ) (j : Fin d) :
    ((weightedLogJetBlock t q₀ v s w).transpose *ᵥ u) j =
      w j * ((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j := by
  change (∑ i, (w j * kacLogDerivativeWeight t (q₀ + i.val) (v j) / s i) * u i) =
    w j * (∑ i, (kacLogDerivativeWeight t (q₀ + i.val) (v j) / s i) * u i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 1000000 in
theorem weighted_separated_logJet_coordinate_bound
    {d q₀ : ℕ} (hq : 0 < q₀) {t : ℝ} (ht : 0 < t)
    (F : Finset ℕ) (v : Fin d → ℕ) (s w u : Fin d → ℝ) (hs : ∀ i, 0 < s i)
    {step R H D Cₙ Cₚ : ℝ} (hStep : 0 < step) (hD : 0 ≤ D) (hN : 0 < Cₙ) (hP : 0 < Cₚ)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |t * (v i : ℝ) - t * (v j : ℝ)|)
    (hZ : ∀ j, (q₀ : ℝ) ≤ t * (v j : ℝ) ∧ t * (v j : ℝ) ≤ (q₀ : ℝ) + H ∧ t * (v j : ℝ) ≤ R)
    (hR : ∀ i : Fin d, ((q₀ + i.val : ℕ) : ℝ) ≤ R)
    (hNorm : ∀ i, t ^ (q₀ + i.val) * s i ≤ Cₙ * Real.sqrt (F.card : ℝ) * kacLogDerivativePeak (q₀ + i.val))
    (hCol : ∀ j, Cₚ ≤ |w j|)
    (hBound : ∀ j, |((weightedLogJetBlock t q₀ v s w).transpose *ᵥ u) j| ≤ D)
    (i : Fin d) :
    |u i| ≤ D * (Cₙ / Cₚ) * kacLogJetInverseBound F q₀ d R step H := by
  let s' (i : Fin d) := s i / Cₙ
  have hs' (i : Fin d) : 0 < s' i := div_pos (hs i) hN
  have hNorm' (i : Fin d) : t ^ (q₀ + i.val) * s' i ≤ Real.sqrt (F.card : ℝ) * kacLogDerivativePeak (q₀ + i.val) := by
    dsimp only [s']
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ Cₙ * Real.sqrt (F.card : ℝ) * kacLogDerivativePeak (q₀ + i.val) := hNorm i
      _ = _ := by ring
  have hUnweighted (j : Fin d) : |((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j| ≤ D / Cₚ := by
    have h := hBound j
    rw [weightedLogJetBlock_transpose_mulVec, abs_mul] at h
    apply (le_div_iff₀ hP).mpr
    calc
      _ = Cₚ * |((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j| := mul_comm _ _
      _ ≤ |w j| * |((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j| :=
        mul_le_mul_of_nonneg_right (hCol j) (abs_nonneg _)
      _ ≤ _ := h
  have hScaled (j : Fin d) : ((kacLogJetBlock t q₀ v s').transpose *ᵥ u) j =
      Cₙ * ((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j := by
    change (∑ k, (kacLogDerivativeWeight t (q₀ + k.val) (v j) / (s k / Cₙ)) * u k) =
      Cₙ * ∑ k, (kacLogDerivativeWeight t (q₀ + k.val) (v j) / s k) * u k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp
  have hBound' (j : Fin d) : |((kacLogJetBlock t q₀ v s').transpose *ᵥ u) j| ≤ Cₙ * D / Cₚ := by
    rw [hScaled, abs_mul, abs_of_pos hN]
    exact (mul_le_mul_of_nonneg_left (hUnweighted j) hN.le).trans_eq (by ring)
  have h := abs_coordinate_le_separated_logJetInverseBound hq ht F v s' u hs' hStep
    (div_nonneg (mul_nonneg hN.le hD) hP.le) hSep hZ hR hNorm' hBound' i
  exact h.trans_eq (by ring)

end KacFiniteMomentLimitSet
