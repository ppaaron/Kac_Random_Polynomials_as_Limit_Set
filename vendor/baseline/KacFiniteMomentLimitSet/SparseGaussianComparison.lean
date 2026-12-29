import KacFiniteMomentLimitSet.SparseGaussianComparisonGrid
import KacFiniteMomentLimitSet.GaussianRealShortIntervalCount
import KacFiniteMomentLimitSet.IntervalRootCountJoin

set_option autoImplicit false

open MeasureTheory Set Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sparse_gaussian_comparison (k : ℕ) (hk : 0 < k) {κ c₀ ρ ε : ℝ}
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
  classical
  obtain ⟨L, hL, hLlo, hLhi, hGrid⟩ := sparse_gaussian_comparison_grid k hk hκ hκ₁ hc₀ hρ
    (half_pos hε) (by norm_num : (0 : ℝ) < 17) D
  have hκHalf : 1 / 2 < κ := by linarith only [hκ]
  have hTail := gaussian_real_short_interval_uniform_count hκHalf hκ₁ hc₀
    (by norm_num : (0 : ℝ) < 1) hρ (half_pos hε) D
  filter_upwards [hGrid, hTail, eventually_ge_atTop (1 : ℝ)] with T hGrid hTail hT
  intro n a b ha hab hLength
  let N : ℕ := ⌈(b - a) / L⌉₊
  let m : ℝ := a + L * (N : ℝ)
  have hRatio : 0 ≤ (b - a) / L := div_nonneg (sub_nonneg.mpr hab) hL.le
  have hCeilLower := Nat.le_ceil ((b - a) / L)
  have hCeilUpper := Nat.ceil_lt_add_one hRatio
  change (b - a) / L ≤ (N : ℝ) at hCeilLower
  change (N : ℝ) < (b - a) / L + 1 at hCeilUpper
  have hbm : b ≤ m := by
    have h := (div_le_iff₀ hL).mp hCeilLower
    dsimp only [m]
    nlinarith only [h]
  have hmUpper : m ≤ b + 1 := by
    have h := mul_lt_mul_of_pos_right hCeilUpper hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h
    dsimp only [m]
    nlinarith only [h, hLhi]
  have hN : (N : ℝ) ≤ 17 * (1 + T) := by
    have hNL : (N : ℝ) * L < b - a + L := by
      have h := mul_lt_mul_of_pos_right hCeilUpper hL
      simpa only [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] using h
    have hLower := mul_le_mul_of_nonneg_left hLlo (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith only [hNL, hLower, hLength, hLhi, hT]
  have hTailLength : m - b ≤ 1 * (1 + T ^ κ) := by
    have hp := Real.rpow_nonneg (zero_le_one.trans hT) κ
    linarith only [hmUpper, hp]
  obtain ⟨Eg, hEg, hPg, hCompare⟩ := hGrid N hN n a ha
  obtain ⟨Er, hEr, hPr, hRemainder⟩ := hTail b m (ha.trans hab) hbm hTailLength
  refine ⟨Eg ∪ Er, hEg.union hEr, ?_, ?_⟩
  · exact (measureReal_union_le Eg Er).trans ((add_le_add hPg hPr).trans_eq (by ring))
  · intro sample hSample c F H hF hReal hH hBound hHReal hExact
    have hsg : sample ∉ Eg := fun h => hSample (Or.inl h)
    have hsr : sample ∉ Er := fun h => hSample (Or.inr h)
    have hTube : closedRealTube a (m + 4) ρ ⊆ closedRealTube a (b + 5) ρ := by
      rintro z ⟨u, hu, hz⟩
      exact ⟨u, ⟨hu.1, by linarith only [hu.2, hmUpper]⟩, hz⟩
    have hLocal : ∀ u ∈ Icc a m, F =ᶠ[𝓝 (u : ℂ)]
        (fun z => gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z) :=
      fun _ _ => Filter.Eventually.of_forall hExact
    have hCount := hCompare sample hsg c F H hF hReal (hH.mono hTube)
      (fun z hz => hBound z (hTube hz))
      (fun u hu => hHReal u ⟨hu.1, by linarith only [hu.2, hmUpper]⟩) hLocal
    have hZero := hRemainder sample hsr (fun _ => 0) (fun _ _ => analyticAt_const)
      (fun _ _ => by simpa only [norm_zero] using (Real.exp_pos _).le) (fun _ _ => rfl)
    simp only [Complex.zero_re, add_zero] at hZero
    have hSub : {u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0} ⊆
        {u | u ∈ Icc a m ∧ (F (u : ℂ)).re = 0} := fun _ hu => ⟨⟨hu.1.1, hu.1.2.trans hbm⟩, hu.2⟩
    have hMonotone : ({u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0}.ncard : ℝ) ≤
        {u | u ∈ Icc a m ∧ (F (u : ℂ)).re = 0}.ncard := Nat.cast_le.mpr (Set.ncard_le_ncard hSub hCount.1)
    have hGaussianLeft := gaussianRegularProcess_compact_zeros_finite sample (Icc a b) isCompact_Icc
    have hJoin := (interval_root_count_join_bounds hab hbm hGaussianLeft hZero.1).2.2
    have hJoinReal : ({u | u ∈ Icc a m ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) ≤
        ({u | u ∈ Icc a b ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) +
          ({u | u ∈ Icc b m ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) := by exact_mod_cast hJoin
    exact ⟨hCount.1.subset hSub, by linarith only [hMonotone, hCount.2, hJoinReal, hZero.2]⟩

end KacFiniteMomentLimitSet
