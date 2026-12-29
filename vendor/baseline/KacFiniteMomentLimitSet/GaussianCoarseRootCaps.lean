import KacFiniteMomentLimitSet.GaussianRealCellCaps
import KacFiniteMomentLimitSet.GridCoarsening
import KacFiniteMomentLimitSet.FiniteIntervalRootCover

set_option autoImplicit false

open MeasureTheory Set Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_coarse_root_uniform_caps {rH : ℝ} (hrH : 0 < rH) :
    ∃ L : ℝ, ∃ M : ℕ, 0 < L ∧ 1 / 16 ≤ L ∧ L ≤ 1 ∧ 0 < M ∧
      ∀ κ c₀ G : ℝ, 3 / 4 < κ → 0 < c₀ → 0 < G → ∀ D : ℝ,
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) → ∀ a : ℝ, 2 ≤ a →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube a (a + L * (N : ℝ)) rH) →
          (∀ z ∈ closedRealTube a (a + L * (N : ℝ)) rH, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc a (a + L * (N : ℝ)), (H (u : ℂ)).im = 0) →
          {u | u ∈ Icc a (a + L * (N : ℝ)) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.Finite ∧
            ∀ j < N, {u | u ∈ Icc (realIntervalCellLeft a L j) (realIntervalCellLeft a L (j + 1)) ∧
              gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard ≤ M * localRootThreshold T := by
  classical
  obtain ⟨l, hl, hl₁, hFine⟩ := gaussian_real_cell_uniform_caps hrH
  let M := gridCoarseningFactor l
  have hM : 0 < M := (gridCoarseningFactor_bounds hl hl₁).1
  let L := l * (M : ℝ)
  have hL : 0 < L := mul_pos hl (Nat.cast_pos.mpr hM)
  have hLlo : 1 / 16 ≤ L := (gridCoarseningFactor_bounds hl hl₁).2.1
  have hLhi : L ≤ 1 := (gridCoarseningFactor_bounds hl hl₁).2.2
  refine ⟨L, M, hL, hLlo, hLhi, hM, ?_⟩
  intro κ c₀ G hκ hc₀ hG D
  have hGM : 0 < G * (M : ℝ) := mul_pos hG (Nat.cast_pos.mpr hM)
  filter_upwards [hFine κ c₀ (G * (M : ℝ)) hκ hc₀ hGM D] with T hFine
  intro N hN a ha
  have hNM : ((N * M : ℕ) : ℝ) ≤ (G * (M : ℝ)) * (1 + T) := by
    have h := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    push_cast
    nlinarith only [h]
  let origins (i : Fin (N * M)) := realIntervalCellLeft a l i.val
  have hOrigins (i : Fin (N * M)) : 2 ≤ origins i :=
    ha.trans (le_add_of_nonneg_right (mul_nonneg hl.le (Nat.cast_nonneg _)))
  obtain ⟨E, hMeas, hProb, hEvent⟩ := hFine (N * M) hNM origins hOrigins
  refine ⟨E, hMeas, hProb, ?_⟩
  intro sample hSample H hH hBound hReal
  let g (u : ℝ) := gaussianRegularProcess u sample + (H (u : ℂ)).re
  have hFineInside (i : Fin (N * M)) :
      Icc (origins i) (origins i + l) ⊆ Icc a (a + L * (N : ℝ)) := by
    intro u hu
    have hi : (i.val : ℝ) + 1 ≤ (N : ℝ) * (M : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hNonneg : 0 ≤ l * (i.val : ℝ) := mul_nonneg hl.le (Nat.cast_nonneg _)
    have hMul := mul_le_mul_of_nonneg_left hi hl.le
    dsimp only [origins, realIntervalCellLeft] at hu
    dsimp only [L]
    exact ⟨by linarith only [hu.1, hNonneg], by nlinarith only [hu.2, hMul]⟩
  have hTube (i : Fin (N * M)) : closedRealTube (origins i) (origins i + l) rH ⊆
      closedRealTube a (a + L * (N : ℝ)) rH := by
    rintro z ⟨u, hu, hzu⟩
    exact ⟨u, hFineInside i hu, hzu⟩
  have hSmallCells (i : Fin (N * M)) :
      {u | u ∈ Icc (origins i) (origins i + l) ∧ g u = 0}.Finite ∧
        {u | u ∈ Icc (origins i) (origins i + l) ∧ g u = 0}.ncard ≤ localRootThreshold T :=
    hEvent sample hSample i H (hH.mono (hTube i))
      (fun z hz => hBound z (hTube i hz)) (fun u hu => hReal u (hFineInside i hu))
  have hCoarse (j : ℕ) (hj : j < N) :
      {u | u ∈ Icc (realIntervalCellLeft a L j) (realIntervalCellLeft a L (j + 1)) ∧ g u = 0}.Finite ∧
        {u | u ∈ Icc (realIntervalCellLeft a L j) (realIntervalCellLeft a L (j + 1)) ∧ g u = 0}.ncard ≤
          M * localRootThreshold T := by
    have hIdx (i : Fin M) : j * M + i.val < N * M := by
      have hMul := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hMul
      omega
    have hCells (i : Fin M) :
        {u | u ∈ Icc (realIntervalCellLeft (realIntervalCellLeft a L j) l i.val)
          (realIntervalCellLeft (realIntervalCellLeft a L j) l i.val + l) ∧ g u = 0}.Finite ∧
          {u | u ∈ Icc (realIntervalCellLeft (realIntervalCellLeft a L j) l i.val)
          (realIntervalCellLeft (realIntervalCellLeft a L j) l i.val + l) ∧ g u = 0}.ncard ≤ localRootThreshold T := by
      rw [coarse_cell_fine_origin a l M j i.val]
      exact hSmallCells ⟨j * M + i.val, hIdx i⟩
    have h := root_count_equally_spaced_cover hl hM hCells
    have hRight : realIntervalCellLeft a L j + l * (M : ℝ) = realIntervalCellLeft a L (j + 1) := by
      simp only [realIntervalCellLeft, Nat.cast_add, Nat.cast_one]
      dsimp only [L]
      ring
    rwa [hRight] at h
  refine ⟨?_, fun j hj => (hCoarse j hj).2⟩
  by_cases hNPos : 0 < N
  · have hCells (i : Fin N) := hCoarse i.val i.isLt
    have hRight (i : Fin N) : realIntervalCellLeft a L i.val + L = realIntervalCellLeft a L (i.val + 1) := by
      simp only [realIntervalCellLeft, Nat.cast_add, Nat.cast_one]
      ring
    have hCells' (i : Fin N) :
        {u | u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ g u = 0}.Finite ∧
          {u | u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ g u = 0}.ncard ≤ M * localRootThreshold T := by
      rw [hRight i]
      exact hCells i
    exact (root_count_equally_spaced_cover hL hNPos hCells').1
  · have hNZero : N = 0 := by omega
    subst N
    apply (Set.finite_singleton a).subset
    rintro u ⟨hu, _⟩
    have hu' : a ≤ u ∧ u ≤ a := by simpa only [Nat.cast_zero, mul_zero, add_zero, Set.mem_Icc] using hu
    have : u = a := le_antisymm hu'.2 hu'.1
    exact this

end KacFiniteMomentLimitSet
