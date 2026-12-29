import KacFiniteMomentLimitSet.SpectralAliasInterpolation

set_option autoImplicit false

open Polynomial Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem spectral_alias_scaled_interpolation (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 < b → ∀ freq ∈ Icc (-Real.pi / b) (Real.pi / b), ∀ A : Fin (k + 1) → ℂ,
      c * (∑ q : Fin (k + 1), ‖A q‖ ^ 2 / b ^ (2 * q.val)) ≤
        ∑ l : Fin (k + 1), ‖∑ q : Fin (k + 1), A q *
          (Complex.I * ((freq + 2 * Real.pi * (l.val : ℝ) / b : ℝ) : ℂ)) ^ q.val‖ ^ 2 := by
  obtain ⟨c, hc, hAlias⟩ := spectralAliasEnergy_uniform_lower k
  refine ⟨c, hc, ?_⟩
  intro b hb freq hfreq A
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let v : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 (fun q => A q / (b : ℂ) ^ q.val)
  have hV (q : Fin (k + 1)) : v q = A q / (b : ℂ) ^ q.val := rfl
  have hBand : b * freq ∈ Icc (-Real.pi) Real.pi := by
    have hL := mul_le_mul_of_nonneg_left hfreq.1 hb.le
    have hU := mul_le_mul_of_nonneg_left hfreq.2 hb.le
    have hCancelL : b * (-Real.pi / b) = -Real.pi := by field_simp
    have hCancelU : b * (Real.pi / b) = Real.pi := by field_simp
    rw [hCancelL] at hL
    rw [hCancelU] at hU
    exact ⟨hL, hU⟩
  have hValue (l : Fin (k + 1)) : spectralAliasValue k (b * freq) (fun q => v q) l =
      ∑ q : Fin (k + 1), A q * (Complex.I * ((freq + 2 * Real.pi * (l.val : ℝ) / b : ℝ) : ℂ)) ^ q.val := by
    have hNode : spectralAliasNode (b * freq) l.val =
        (b : ℂ) * (Complex.I * ((freq + 2 * Real.pi * (l.val : ℝ) / b : ℝ) : ℂ)) := by
      unfold spectralAliasNode
      push_cast
      field_simp
      <;> ring
    unfold spectralAliasValue
    apply sum_congr rfl
    intro q _
    dsimp only
    rw [hV, hNode, mul_pow]
    field_simp
  have hNorm : ‖v‖ ^ 2 = ∑ q : Fin (k + 1), ‖A q‖ ^ 2 / b ^ (2 * q.val) := by
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_congr rfl
    intro q _
    rw [hV, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, div_pow, ← pow_mul, Nat.mul_comm q.val 2]
  have h := hAlias (b * freq) hBand v
  rw [hNorm] at h
  unfold spectralAliasEnergy at h
  simp_rw [hValue] at h
  exact h

theorem spectral_alias_coefficient_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ freq ∈ Icc (-Real.pi / b) (Real.pi / b), ∀ A : Fin (k + 1) → ℂ,
      c * (∑ q : Fin (k + 1), ‖A q‖ ^ 2) ≤
        ∑ l : Fin (k + 1), ‖∑ q : Fin (k + 1), A q *
          (Complex.I * ((freq + 2 * Real.pi * (l.val : ℝ) / b : ℝ) : ℂ)) ^ q.val‖ ^ 2 := by
  obtain ⟨c, hc, hScaled⟩ := spectral_alias_scaled_interpolation k
  refine ⟨c, hc, ?_⟩
  intro b hb hb₁ freq hfreq A
  apply le_trans _ (hScaled b hb freq hfreq A)
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply sum_le_sum
  intro q _
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hb.le hb₁)

end KacFiniteMomentLimitSet
