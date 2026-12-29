import KacFiniteMomentLimitSet.SlowNatGrowth
import KacFiniteMomentLimitSet.SparseAllSparsitiesComparison
import KacFiniteMomentLimitSet.ShortCellSamplingScales

set_option autoImplicit false

open Set MeasureTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

def SparseGaussianUpperAt (k : ℕ) (κ c₀ ρ ε D T : ℝ) : Prop :=
  ∀ n : Fin k → ℕ, ∀ a b : ℝ, 2 ≤ a → a ≤ b → b - a ≤ T →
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
            ({u | u ∈ Icc a b ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) + ε * T

theorem eventually_sparse_gaussian_upper_at (k : ℕ) {κ c₀ ρ ε : ℝ}
    (hκ : 3 / 4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, SparseGaussianUpperAt k κ c₀ ρ ε D T :=
  sparse_gaussian_comparison_all_sparsities k hκ hκ₁ hc₀ hρ hε D

theorem exists_slow_sparse_gaussian_comparison (A : ℕ) {κ c₀ ρ : ℝ}
    (hκ : 3 / 4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (D : ℝ) :
    ∃ q : ℝ → ℕ, Monotone q ∧ (∀ T, 1 ≤ q T) ∧ Tendsto q atTop atTop ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, (q T : ℝ) * T ^ κ ≤ η * T) ∧
      ∀ᶠ T : ℝ in atTop, (q T : ℝ) ≤ T ^ ((1 - κ) / 2) ∧
        ∀ k ≤ A * q T, SparseGaussianUpperAt k κ c₀ ρ (1 / ((q T : ℝ) + 1)) D T := by
  let P (j : ℕ) (T : ℝ) : Prop := ∀ k ≤ A * j,
    SparseGaussianUpperAt k κ c₀ ρ (1 / ((j : ℝ) + 1)) D T
  have hP (j : ℕ) : ∀ᶠ T : ℝ in atTop, P j T := by
    have hEach (k : ℕ) := eventually_sparse_gaussian_upper_at k hκ hκ₁ hc₀ hρ
      (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)) D
    have hAll := (Filter.eventually_all_finset (Finset.range (A * j + 1))).mpr (fun k _ => hEach k)
    filter_upwards [hAll] with T hAll
    exact fun k hk => hAll k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hExponent : 0 < (1 - κ) / 2 := half_pos (sub_pos.mpr hκ₁)
  obtain ⟨q, hMono, hOne, hTop, hEvent⟩ := exists_slow_nat_growth P hP hExponent
  refine ⟨q, hMono, hOne, hTop, ?_, ?_⟩
  · intro η hη
    have hp : (1 - κ) / 2 + κ < 1 := by linarith only [hκ₁]
    filter_upwards [hEvent, eventually_rpow_below_linear hp hη 1, eventually_ge_atTop (1 : ℝ)]
      with T hEvent hSmall hT
    have hMul := mul_le_mul_of_nonneg_right hEvent.1 (Real.rpow_nonneg (zero_le_one.trans hT) κ)
    rw [← Real.rpow_add (zero_lt_one.trans_le hT)] at hMul
    exact hMul.trans (by simpa only [one_mul] using hSmall)
  · filter_upwards [hEvent] with T hEvent
    exact ⟨hEvent.1, hEvent.2 (q T) le_rfl⟩

end KacFiniteMomentLimitSet
