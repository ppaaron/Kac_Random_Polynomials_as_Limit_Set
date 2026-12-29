import KacFiniteMomentLimitSet.SparseGaussianComparison

set_option autoImplicit false

open Set Filter MeasureTheory KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sparseComplexTanhProfile_zero_padding {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (z : ℂ) :
    sparseComplexTanhProfile (Fin.cases 0 c) (Fin.cases 0 n) z = sparseComplexTanhProfile c n z := by
  simp only [sparseComplexTanhProfile, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Complex.ofReal_zero, zero_mul, zero_add]

theorem sparse_gaussian_comparison_all_sparsities (k : ℕ) {κ c₀ ρ ε : ℝ}
    (hκ : 3 / 4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ n : Fin k → ℕ, ∀ a b : ℝ, 2 ≤ a → a ≤ b → b - a ≤ T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 8 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ c : Fin k → ℝ, ∀ F H : ℂ → ℂ,
          (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
          (∀ u : ℝ, 0 < u → (F (u : ℂ)).im = 0) →
          AnalyticOnNhd ℂ H (closedRealTube a (b + 5) ρ) →
          (∀ z ∈ closedRealTube a (b + 5) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc a (b + 5), (H (u : ℂ)).im = 0) →
          (∀ z, F z = gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z) →
          {u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0}.Finite ∧
            ({u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0}.ncard : ℝ) ≤
              ({u | u ∈ Icc a b ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) + ε * T := by
  filter_upwards [sparse_gaussian_comparison (k + 1) (Nat.succ_pos k) hκ hκ₁ hc₀ hρ hε D] with T hTail
  intro n a b ha hab hLength
  obtain ⟨E, hMeas, hProb, hCount⟩ := hTail (Fin.cases 0 n) a b ha hab hLength
  refine ⟨E, hMeas, hProb, ?_⟩
  intro sample hSample c F H hF hReal hH hBound hHReal hExact
  exact hCount sample hSample (Fin.cases 0 c) F H hF hReal hH hBound hHReal
    (fun z => by rw [sparseComplexTanhProfile_zero_padding]; exact hExact z)

end KacFiniteMomentLimitSet
