import KacFiniteMomentLimitSet.GaussianSmallAnalyticComparisonGrid
import KacFiniteMomentLimitSet.GaussianRealShortIntervalCount
import KacFiniteMomentLimitSet.IntervalRootCountJoin

set_option autoImplicit false

open MeasureTheory Set Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_small_analytic_comparison {κ ε c₀ ρ : ℝ}
    (hκ : 3 / 4 < κ) (hκ₁ : κ < 1) (hε : 0 < ε) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, 2 ≤ a → a ≤ b → b - a ≤ T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 5 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b ρ) →
          (∀ z ∈ closedRealTube a b ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc a b, (H (u : ℂ)).im = 0) →
          {u | u ∈ Icc a b ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.Finite ∧
            |({u | u ∈ Icc a b ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) -
              ({u | u ∈ Icc a b ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard : ℝ)| ≤ ε * T := by
  classical
  obtain ⟨L, hL, hLlo, hLhi, hGrid⟩ := gaussian_small_analytic_comparison_grid hκ
    (half_pos hε) hc₀ (by norm_num : (0 : ℝ) < 16) hρ D
  have hκHalf : 1 / 2 < κ := by linarith only [hκ]
  have hQuarter : 0 < ε / 4 := by positivity
  have hTail := gaussian_real_short_interval_uniform_count hκHalf hκ₁ hc₀
    (by norm_num : (0 : ℝ) < 1) hρ hQuarter D
  filter_upwards [hGrid, hTail, eventually_ge_atTop (1 : ℝ)] with T hGrid hTail hT
  intro a b ha hab hLength
  let N : ℕ := ⌊(b - a) / L⌋₊
  let m : ℝ := a + L * (N : ℝ)
  have hFloor : (N : ℝ) ≤ (b - a) / L := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hL.le)
  have hStep : L * (N : ℝ) ≤ b - a := by
    have h := (le_div_iff₀ hL).mp hFloor
    nlinarith only [h]
  have ham : a ≤ m := le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _))
  have hmb : m ≤ b := by dsimp only [m]; linarith only [hStep]
  have hMa : 2 ≤ m := ha.trans ham
  have hN : (N : ℝ) ≤ 16 * (1 + T) := by
    have hLower := mul_le_mul_of_nonneg_right hLlo (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith only [hLower, hStep, hLength]
  have hRemainder : b - m ≤ 1 := by
    have h := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((b - a) / L))
    change b - a < ((N : ℝ) + 1) * L at h
    dsimp only [m]
    nlinarith only [h, hLhi]
  have hTailLength : b - m ≤ 1 * (1 + T ^ κ) := by
    have hp := Real.rpow_nonneg (zero_le_one.trans hT) κ
    linarith only [hRemainder, hp]
  obtain ⟨Eg, hEg, hPg, hCompare⟩ := hGrid N hN a ha
  obtain ⟨Er, hEr, hPr, hRemainderCount⟩ := hTail m b hMa hmb hTailLength
  refine ⟨Eg ∪ Er, hEg.union hEr, ?_, ?_⟩
  · exact (measureReal_union_le Eg Er).trans ((add_le_add hPg hPr).trans_eq (by ring))
  · intro sample hSample H hH hBound hReal
    have hsg : sample ∉ Eg := fun h => hSample (Or.inl h)
    have hsr : sample ∉ Er := fun h => hSample (Or.inr h)
    have hTubeLeft : closedRealTube a m ρ ⊆ closedRealTube a b ρ := by
      rintro z ⟨u, hu, hz⟩
      exact ⟨u, ⟨hu.1, hu.2.trans hmb⟩, hz⟩
    have hTubeRight : closedRealTube m b ρ ⊆ closedRealTube a b ρ := by
      rintro z ⟨u, hu, hz⟩
      exact ⟨u, ⟨ham.trans hu.1, hu.2⟩, hz⟩
    have hLeft := hCompare sample hsg H (hH.mono hTubeLeft)
      (fun z hz => hBound z (hTubeLeft hz)) (fun u hu => hReal u ⟨hu.1, hu.2.trans hmb⟩)
    have hRight := hRemainderCount sample hsr H (hH.mono hTubeRight)
      (fun z hz => hBound z (hTubeRight hz)) (fun u hu => hReal u ⟨ham.trans hu.1, hu.2⟩)
    have hZero := hRemainderCount sample hsr (fun _ => 0) (fun _ _ => analyticAt_const)
      (fun _ _ => by simpa only [norm_zero] using (Real.exp_pos _).le) (fun _ _ => rfl)
    simp only [Complex.zero_re, add_zero] at hZero
    let g (u : ℝ) := gaussianRegularProcess u sample + (H (u : ℂ)).re
    have hFLeft := gaussianRegularProcess_compact_zeros_finite sample (Icc a m) isCompact_Icc
    have hJoin := abs_interval_root_count_join ham hmb hFLeft hZero.1 hLeft.1 hRight.1
    refine ⟨(interval_root_count_join_bounds ham hmb hLeft.1 hRight.1).1, ?_⟩
    exact hJoin.trans (by linarith only [hLeft.2, hRight.2, hZero.2])

end KacFiniteMomentLimitSet
