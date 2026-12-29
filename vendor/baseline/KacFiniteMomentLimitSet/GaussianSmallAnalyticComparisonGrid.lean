import KacFiniteMomentLimitSet.GaussianCoarseRootCaps
import KacFiniteMomentLimitSet.BadCellRootBudget
import KacFiniteMomentLimitSet.GaussianPartitionCountComparison
import KacFiniteMomentLimitSet.AnalyticTubeRealC1

set_option autoImplicit false

open MeasureTheory Set Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_small_analytic_comparison_grid {κ ε c₀ G ρ : ℝ}
    (hκ : 3 / 4 < κ) (hε : 0 < ε) (hc₀ : 0 < c₀) (hG : 0 < G) (hρ : 0 < ρ) (D : ℝ) :
    ∃ L : ℝ, 0 < L ∧ 1 / 16 ≤ L ∧ L ≤ 1 ∧
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) → ∀ a : ℝ, 2 ≤ a →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 3 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube a (a + L * (N : ℝ)) ρ) →
          (∀ z ∈ closedRealTube a (a + L * (N : ℝ)) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc a (a + L * (N : ℝ)), (H (u : ℂ)).im = 0) →
          {u | u ∈ Icc a (a + L * (N : ℝ)) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.Finite ∧
            |({u | u ∈ Icc a (a + L * (N : ℝ)) ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) -
              ({u | u ∈ Icc a (a + L * (N : ℝ)) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard : ℝ)| ≤ ε * T := by
  classical
  obtain ⟨L, M, hL, hLlo, hLhi, hM, hCaps⟩ := gaussian_coarse_root_uniform_caps hρ
  obtain ⟨η, hη, hBudget⟩ := eventually_bad_cell_root_budget (Nat.cast_pos.mpr hM) hε
  obtain ⟨B, hB, hCompare⟩ := gaussian_partition_count_comparison hκ hη (half_pos hc₀) hG D
  have hκPos : 0 < κ := by linarith only [hκ]
  have hC1 := eventually_analytic_tube_real_C1_small hκPos hc₀ hρ
  refine ⟨L, hL, hLlo, hLhi, ?_⟩
  filter_upwards [hCaps κ c₀ G hκ hc₀ hG D, hCompare, hC1, hBudget]
    with T hCaps hCompare hC1 hBudget
  intro N hN a ha
  let x : ℕ → ℝ := realIntervalCellLeft a L
  have hx (j : ℕ) : 1 / 16 ≤ x (j + 1) - x j ∧ x (j + 1) - x j ≤ 1 := by
    have he : x (j + 1) - x j = L := by
      dsimp only [x, realIntervalCellLeft]
      push_cast
      ring
    rw [he]
    exact ⟨hLlo, hLhi⟩
  obtain ⟨Ec, hEc, hPc, hCounts⟩ := hCaps N hN a ha
  obtain ⟨Et, hEt, hPt, hStable⟩ := hCompare N hN x hx
  refine ⟨Ec ∪ Et, hEc.union hEt, ?_, ?_⟩
  · exact (measureReal_union_le Ec Et).trans ((add_le_add hPc hPt).trans_eq (by ring))
  · intro sample hSample H hH hBound hReal
    have hsc : sample ∉ Ec := fun h => hSample (Or.inl h)
    have hst : sample ∉ Et := fun h => hSample (Or.inr h)
    let g : ℝ → ℝ := fun u => gaussianRegularProcess u sample + (H (u : ℂ)).re
    have hGCap := hCounts sample hsc H hH hBound hReal
    have hFCap := hCounts sample hsc (fun _ => 0)
      (fun _ _ => analyticAt_const) (fun _ _ => by simpa only [norm_zero] using (Real.exp_pos _).le)
      (fun _ _ => rfl)
    simp only [Complex.zero_re, add_zero] at hFCap
    have hg : ContinuousOn g (Icc (x 0) (x N)) := by
      have hCont := (analytic_tube_real_C1_bound hρ hH hBound).1
      simpa only [x, realIntervalCellLeft, Nat.cast_zero, mul_zero, add_zero] using
        (gaussianRegularProcess_continuous sample).continuousOn.add hCont
    have hFinite : {u | u ∈ Icc (x 0) (x N) ∧ g u = 0}.Finite := by
      simpa only [g, x, realIntervalCellLeft, Nat.cast_zero, mul_zero, add_zero] using hGCap.1
    have hClose (u : ℝ) (hu : u ∈ Icc (x 0) (x N)) :
        |gaussianRegularProcess u sample - g u| < Real.exp (-(c₀ / 2) * T ^ κ) ∧
          |deriv (fun t => gaussianRegularProcess t sample) u - deriv g u| < Real.exp (-(c₀ / 2) * T ^ κ) := by
      have hu' : u ∈ Icc a (a + L * (N : ℝ)) := by
        simpa only [x, realIntervalCellLeft, Nat.cast_zero, mul_zero, add_zero] using hu
      have hSmall := hC1 a (a + L * (N : ℝ)) H hH hBound u hu'
      have hPoint : (u : ℂ) ∈ closedRealTube a (a + L * (N : ℝ)) ρ :=
        ⟨u, hu', by simpa only [sub_self, norm_zero] using hρ.le⟩
      have hDG := (gaussianRegularProcess_analytic sample u (Set.mem_univ u)).differentiableAt.hasDerivAt
      have hDH := ((hH (u : ℂ) hPoint).differentiableAt.hasDerivAt.real_of_complex)
      have hd := hDG.add hDH
      change HasDerivAt g _ u at hd
      have hdH := hDH.deriv
      refine ⟨?_, ?_⟩
      · rw [show gaussianRegularProcess u sample - g u = -(H (u : ℂ)).re by dsimp only [g]; ring, abs_neg]
        exact hSmall.1
      · rw [hd.deriv, ← hdH]
        rw [show deriv (fun t => gaussianRegularProcess t sample) u -
          (deriv (fun t => gaussianRegularProcess t sample) u + deriv (fun t : ℝ => (H (t : ℂ)).re) u) =
            -deriv (fun t : ℝ => (H (t : ℂ)).re) u by ring, abs_neg]
        exact hSmall.2
    have hCap (j : ℕ) (hj : j < N) :
        {u | u ∈ Icc (x j) (x (j + 1)) ∧ gaussianRegularProcess u sample = 0}.ncard ≤ M * localRootThreshold T ∧
          {u | u ∈ Icc (x j) (x (j + 1)) ∧ g u = 0}.ncard ≤ M * localRootThreshold T :=
      ⟨hFCap.2 j hj, hGCap.2 j hj⟩
    have h := hStable sample hst g hg hFinite hClose (M * localRootThreshold T) hCap
    have hError : 1 + 2 * ((M * localRootThreshold T : ℕ) : ℝ) *
        ((64 * smallJetCellThreshold η T : ℕ) : ℝ) ≤ ε * T := by
      push_cast
      convert hBudget using 1 <;> ring
    refine ⟨hGCap.1, ?_⟩
    have hh := h.trans hError
    simpa only [g, x, realIntervalCellLeft, Nat.cast_zero, mul_zero, add_zero] using hh

end KacFiniteMomentLimitSet
