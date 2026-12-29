import KacLimitSet2611.GaussianPartitionBadCells
import KacFiniteMomentLimitSet.SmallJetCellBudget

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def gaussianCellJetGridSize (B T δ : ℝ) : ℕ := ⌈B * T / δ⌉₊

theorem gaussianCellJetGrid_mesh (B T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    B * T / ((gaussianCellJetGridSize B T δ : ℝ) + 1) ≤ δ := by
  have h := (div_le_iff₀ hδ).mp (Nat.le_ceil (B * T / δ))
  change B * T ≤ (gaussianCellJetGridSize B T δ : ℝ) * δ at h
  apply (div_le_iff₀ (by positivity)).mpr
  change B * T ≤ δ * ((gaussianCellJetGridSize B T δ : ℝ) + 1)
  nlinarith only [h, hδ]

theorem gaussianCellJetGrid_size {B T δ : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (gaussianCellJetGridSize B T δ : ℝ) + 2 ≤ (B + 3) * T / δ := by
  have hCeil := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hB (zero_le_one.trans hT)) hδ.le)
  change (gaussianCellJetGridSize B T δ : ℝ) < B * T / δ + 1 at hCeil
  apply (le_div_iff₀ hδ).mpr
  have h := mul_lt_mul_of_pos_right hCeil hδ
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
  nlinarith only [h, hδ₁, hT]

theorem gaussianCellJetGrid_probability_budgets {G B T δ : ℝ} (hG : 0 < G) (hB : 0 < B)
    (hT : 1 ≤ T) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ G * (1 + T)) :
    (((N : ℝ) * 2) * (2 * δ) ≤ (128 * G * (B + 3)) * T ^ 2 * δ) ∧
      (((N : ℝ) * ((gaussianCellJetGridSize B T δ : ℝ) + 2)) * (4 * δ) ^ 2 ≤
        (128 * G * (B + 3)) * T ^ 2 * δ) := by
  have hN' : (N : ℝ) ≤ 2 * G * T := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hT] : 1 + T ≤ 2 * T) hG.le
    nlinarith only [hN, h]
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hSquare : T ≤ T ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hT) hT₀]
  constructor
  · have hOne := mul_le_mul_of_nonneg_right hN' hδ.le
    have hTwo := mul_le_mul_of_nonneg_left hSquare (mul_nonneg hG.le hδ.le)
    have hThree := mul_nonneg (mul_nonneg hG.le (sq_nonneg T)) hδ.le
    have hFour := mul_nonneg (mul_nonneg (mul_nonneg hG.le hB.le) (sq_nonneg T)) hδ.le
    nlinarith only [hOne, hTwo, hThree, hFour]
  · calc
      _ ≤ ((2 * G * T) * ((B + 3) * T / δ)) * (4 * δ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hN' (gaussianCellJetGrid_size hB.le hT hδ hδ₁) (by positivity) (by positivity)) (sq_nonneg _)
      _ = (32 * G * (B + 3)) * T ^ 2 * δ := by field_simp; ring
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hG.le (by linarith only [hB] : 0 ≤ B + 3)) (sq_nonneg T)) hδ.le]

theorem gaussian_partition_bad_cell_exponential_tail {κ ε c₀ G B : ℝ}
    (hκ : 3 / 4 < κ) (hε : 0 < ε) (hc₀ : 0 < c₀) (hG : 0 < G) (hB : 0 < B) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) → ∀ x : ℕ → ℝ,
      (∀ j : ℕ, 1 / 16 ≤ x (j + 1) - x j ∧ x (j + 1) - x j ≤ 1) →
      gaussianCoefficientMeasure.real (gaussianPartitionBadCellExcess N x
        (gaussianCellJetGridSize B T (Real.exp (-c₀ * T ^ κ))) (smallJetCellThreshold ε T)
        (Real.exp (-c₀ * T ^ κ))) ≤ Real.exp (-D * T) := by
  have hC : 0 < 128 * G * (B + 3) := by positivity
  have hBudget := eventually_small_jet_cell_exponential_budget hκ hε hc₀ hC
    one_le_gaussianBadCellCovarianceFactor (D + 1)
  filter_upwards [hBudget, eventually_ge_atTop (Real.log 64), eventually_ge_atTop (1 : ℝ)]
    with T hBudget hLog hT
  intro N hN x hx
  let δ : ℝ := Real.exp (-c₀ * T ^ κ)
  have hδ : 0 < δ := Real.exp_pos _
  have hδ₁ : δ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le)
    (Real.rpow_nonneg (zero_le_one.trans hT) κ))
  have hPair := gaussianCellJetGrid_probability_budgets hG hB hT hδ hδ₁ hN
  have h := gaussianPartitionBadCellExcess_measureReal_le (k := smallJetCellThreshold ε T) hx hδ.le (by positivity :
    0 ≤ (128 * G * (B + 3)) * T ^ 2 * δ) hPair.1 hPair.2
  have h64 : (64 : ℝ) ≤ Real.exp T := (Real.log_le_iff_le_exp (by norm_num)).mp hLog
  calc
    _ ≤ _ := h
    _ ≤ 64 * Real.exp (-(D + 1) * T) := mul_le_mul_of_nonneg_left hBudget (by norm_num)
    _ ≤ Real.exp T * Real.exp (-(D + 1) * T) := mul_le_mul_of_nonneg_right h64 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
