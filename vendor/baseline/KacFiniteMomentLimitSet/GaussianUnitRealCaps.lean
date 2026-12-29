import KacFiniteMomentLimitSet.GaussianRealCellCaps
import KacFiniteMomentLimitSet.FiniteIntervalRootCover

set_option autoImplicit false

open MeasureTheory Set Filter Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem gaussian_unit_real_uniform_caps {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ J : ℕ, 0 < J ∧ ∀ κ c₀ G : ℝ, 3 / 4 < κ → 0 < c₀ → 0 < G → ∀ D : ℝ,
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ a : Fin N → ℝ, (∀ i, 2 ≤ a i) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ i : Fin N, ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube (a i) (a i + 2) ρ) →
          (∀ z ∈ closedRealTube (a i) (a i + 2) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc (a i) (a i + 2), (H (u : ℂ)).im = 0) →
          {u | u ∈ Icc (a i) (a i + 1) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.Finite ∧
            {u | u ∈ Icc (a i) (a i + 1) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard ≤ J * localRootThreshold T := by
  classical
  obtain ⟨l, hl, hl₁, hFine⟩ := gaussian_real_cell_uniform_caps hρ
  let J : ℕ := ⌈1 / l⌉₊
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity : 0 < 1 / l)
  have hJlo : 1 ≤ l * (J : ℝ) := by
    have h := (div_le_iff₀ hl).mp (Nat.le_ceil (1 / l))
    nlinarith only [h]
  have hJhi : l * (J : ℝ) ≤ 2 := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / l)) hl
    have he : l * (1 / l + 1) = 1 + l := by field_simp
    rw [he] at h
    linarith only [h, hl₁]
  refine ⟨J, hJ, ?_⟩
  intro κ c₀ G hκ hc₀ hG D
  have hGJ : 0 < G * (J : ℝ) := mul_pos hG (Nat.cast_pos.mpr hJ)
  filter_upwards [hFine κ c₀ (G * (J : ℝ)) hκ hc₀ hGJ D] with T hFine
  intro N hN a ha
  let e : Fin N × Fin J ≃ Fin (N * J) := finProdFinEquiv
  let origins (p : Fin (N * J)) := realIntervalCellLeft (a (e.symm p).1) l (e.symm p).2.val
  have hOrigins (p : Fin (N * J)) : 2 ≤ origins p :=
    (ha _).trans (le_add_of_nonneg_right (mul_nonneg hl.le (Nat.cast_nonneg _)))
  have hNJ : ((N * J : ℕ) : ℝ) ≤ (G * (J : ℝ)) * (1 + T) := by
    have h := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    push_cast
    nlinarith only [h]
  obtain ⟨E, hMeas, hProb, hEvent⟩ := hFine (N * J) hNJ origins hOrigins
  refine ⟨E, hMeas, hProb, ?_⟩
  intro sample hSample i H hH hBound hReal
  have hInside (j : Fin J) :
      Icc (realIntervalCellLeft (a i) l j.val) (realIntervalCellLeft (a i) l j.val + l) ⊆ Icc (a i) (a i + 2) := by
    intro u hu
    have hj : (j.val : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hMul := mul_le_mul_of_nonneg_left hj hl.le
    have hNonneg := mul_nonneg hl.le (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)
    dsimp only [realIntervalCellLeft] at hu
    exact ⟨by linarith only [hu.1, hNonneg], by nlinarith only [hu.2, hMul, hJhi]⟩
  have hTube (j : Fin J) :
      closedRealTube (realIntervalCellLeft (a i) l j.val) (realIntervalCellLeft (a i) l j.val + l) ρ ⊆
        closedRealTube (a i) (a i + 2) ρ := by
    rintro z ⟨u, hu, hz⟩
    exact ⟨u, hInside j hu, hz⟩
  have hCells (j : Fin J) :
      {u | u ∈ Icc (realIntervalCellLeft (a i) l j.val) (realIntervalCellLeft (a i) l j.val + l) ∧
        gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.Finite ∧
      {u | u ∈ Icc (realIntervalCellLeft (a i) l j.val) (realIntervalCellLeft (a i) l j.val + l) ∧
        gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard ≤ localRootThreshold T := by
    have hp : origins (e (i, j)) = realIntervalCellLeft (a i) l j.val := by
      simp only [origins, Equiv.symm_apply_apply]
    have h := hEvent sample hSample (e (i, j)) H
    rw [hp] at h
    exact h (hH.mono (hTube j)) (fun z hz => hBound z (hTube j hz)) (fun u hu => hReal u (hInside j hu))
  have hCover : ∀ u ∈ Icc (a i) (a i + 1), ∃ j : Fin J,
      u ∈ Icc (realIntervalCellLeft (a i) l j.val) (realIntervalCellLeft (a i) l j.val + l) := by
    intro u hu
    exact equally_spaced_intervals_cover hl hJ ⟨hu.1, hu.2.trans (by linarith only [hJlo])⟩
  have h := finite_root_cover_count (fun j : Fin J => realIntervalCellLeft (a i) l j.val)
    (fun j => realIntervalCellLeft (a i) l j.val + l) hCover (fun j => (hCells j).1)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∑ _j : Fin J, localRootThreshold T := sum_le_sum (fun j _ => (hCells j).2)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

end KacFiniteMomentLimitSet
