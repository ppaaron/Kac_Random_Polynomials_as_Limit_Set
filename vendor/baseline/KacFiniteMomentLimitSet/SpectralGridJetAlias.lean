import KacFiniteMomentLimitSet.SpectralGridPeriodicity
import KacFiniteMomentLimitSet.SpectralJetExpansion
import KacFiniteMomentLimitSet.GaussianSpectralDensity
import KacFiniteMomentLimitSet.SpectralAliasScaling

set_option autoImplicit false

open MeasureTheory Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def spectralGridJetAmplitude (N k : ℕ) (a : Fin N → Fin (k + 1) → ℝ) (u₀ b freq : ℝ) : ℂ :=
  spectralJetAmplitude (fun p : Fin N × Fin (k + 1) => a p.1 p.2)
    (fun p => p.2.val) (fun p => u₀ + b * (p.1.val : ℝ)) freq

noncomputable def spectralGridJetCoefficient (N k : ℕ) (a : Fin N → Fin (k + 1) → ℝ) (b freq : ℝ) (q : Fin (k + 1)) : ℂ :=
  spectralGridAmplitude N (fun i => (a i q : ℂ)) b freq

theorem spectralGridJetAmplitude_factorization (N k : ℕ) (a : Fin N → Fin (k + 1) → ℝ) (u₀ b freq : ℝ) :
    spectralGridJetAmplitude N k a u₀ b freq = Complex.exp (Complex.I * ((freq * u₀ : ℝ) : ℂ)) *
      (∑ q : Fin (k + 1), spectralGridJetCoefficient N k a b freq q * (Complex.I * (freq : ℂ)) ^ q.val) := by
  have hPhase (i : Fin N) : Complex.exp (Complex.I * ((freq * (u₀ + b * (i.val : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((freq * u₀ : ℝ) : ℂ)) * spectralGridWave b i.val freq := by
    unfold spectralGridWave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold spectralGridJetAmplitude spectralJetAmplitude spectralJetFeature
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [hPhase]
  unfold spectralGridJetCoefficient spectralGridAmplitude
  calc
    _ = Complex.exp (Complex.I * ((freq * u₀ : ℝ) : ℂ)) *
        (∑ i : Fin N, ∑ q : Fin (k + 1), (a i q : ℂ) * spectralGridWave b i.val freq * (Complex.I * (freq : ℂ)) ^ q.val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    _ = Complex.exp (Complex.I * ((freq * u₀ : ℝ) : ℂ)) *
        (∑ q : Fin (k + 1), ∑ i : Fin N, (a i q : ℂ) * spectralGridWave b i.val freq * (Complex.I * (freq : ℂ)) ^ q.val) := by
      congr 1
      exact sum_comm
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro q _
      rw [sum_mul]

theorem spectralGridJetAmplitude_alias_norm (N k : ℕ) (a : Fin N → Fin (k + 1) → ℝ)
    (u₀ : ℝ) {b : ℝ} (hb : 0 < b) (l : ℕ) (freq : ℝ) :
    ‖spectralGridJetAmplitude N k a u₀ b (freq + 2 * Real.pi * (l : ℝ) / b)‖ =
      ‖∑ q : Fin (k + 1), spectralGridJetCoefficient N k a b freq q *
        (Complex.I * ((freq + 2 * Real.pi * (l : ℝ) / b : ℝ) : ℂ)) ^ q.val‖ := by
  rw [spectralGridJetAmplitude_factorization, norm_mul]
  have hExp : ‖Complex.exp (Complex.I * (((freq + 2 * Real.pi * (l : ℝ) / b) * u₀ : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  rw [hExp, one_mul]
  unfold spectralGridJetCoefficient
  simp_rw [spectralGridAmplitude_alias N _ hb l freq]

theorem spectral_grid_jet_alias_point_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ a : Fin N → Fin (k + 1) → ℝ, ∀ u₀ b : ℝ,
      0 < b → b ≤ 1 → ∀ freq ∈ Icc (-Real.pi / b) (Real.pi / b),
      ((c / 2) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) *
        (∑ q : Fin (k + 1), ‖spectralGridJetCoefficient N k a b freq q‖ ^ 2) ≤
      ∑ l : Fin (k + 1), ‖spectralGridJetAmplitude N k a u₀ b (freq + 2 * Real.pi * (l.val : ℝ) / b)‖ ^ 2 *
        gaussianSpectralDensity (freq + 2 * Real.pi * (l.val : ℝ) / b) := by
  obtain ⟨c, hc, hAlias⟩ := spectral_alias_coefficient_lower k
  refine ⟨c, hc, ?_⟩
  intro N a u₀ b hb hb₁ freq hfreq
  have h := hAlias b hb hb₁ freq hfreq (spectralGridJetCoefficient N k a b freq)
  have hCoefficients : c * (∑ q : Fin (k + 1), ‖spectralGridJetCoefficient N k a b freq q‖ ^ 2) ≤
      ∑ l : Fin (k + 1), ‖spectralGridJetAmplitude N k a u₀ b (freq + 2 * Real.pi * (l.val : ℝ) / b)‖ ^ 2 := by
    convert h using 1
    apply sum_congr rfl
    intro l _
    rw [spectralGridJetAmplitude_alias_norm N k a u₀ hb]
  let L : ℝ := (1 / 2) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  calc
    _ = L * (c * ∑ q : Fin (k + 1), ‖spectralGridJetCoefficient N k a b freq q‖ ^ 2) := by dsimp only [L]; ring
    _ ≤ L * ∑ l : Fin (k + 1), ‖spectralGridJetAmplitude N k a u₀ b (freq + 2 * Real.pi * (l.val : ℝ) / b)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hCoefficients hL
    _ = ∑ l : Fin (k + 1), L * ‖spectralGridJetAmplitude N k a u₀ b (freq + 2 * Real.pi * (l.val : ℝ) / b)‖ ^ 2 := mul_sum _ _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro l _
      have hLower := gaussianSpectralDensity_alias_lower k hb hfreq l
      have hMul := mul_le_mul_of_nonneg_right hLower
        (sq_nonneg ‖spectralGridJetAmplitude N k a u₀ b (freq + 2 * Real.pi * (l.val : ℝ) / b)‖)
      exact hMul.trans_eq (by ring)

end KacFiniteMomentLimitSet
