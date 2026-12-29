import KacFiniteMomentLimitSet.UniformMomentScales
import KacFiniteMomentLimitSet.GaussianCoreTailScales
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def sparseCoreLeft (T q : ℝ) : ℝ := Real.log (sparseBlockScale T q : ℝ) / 2 + 1

noncomputable def sparseCoreRight (T : ℝ) : ℝ := gaussianCoreRight T - 6

theorem sparseBlockScale_log_upper {T q : ℝ} (hT : 0 ≤ T) (hq : 0 < q) :
    Real.log (sparseBlockScale T q : ℝ) ≤ T / q + Real.log 2 := by
  have hExp : 1 ≤ Real.exp (T / q) := Real.one_le_exp (div_nonneg hT hq.le)
  have hCeil := Nat.ceil_lt_add_one (Real.exp_pos (T / q)).le
  change (sparseBlockScale T q : ℝ) < Real.exp (T / q) + 1 at hCeil
  have hUpper : (sparseBlockScale T q : ℝ) ≤ 2 * Real.exp (T / q) := by linarith only [hCeil, hExp]
  have h := Real.log_le_log (Nat.cast_pos.mpr (sparseBlockScale_pos T q)) hUpper
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at h
  linarith only [h]

theorem sparse_core_tube_in_rectangle {T q ρ : ℝ} (hρ : ρ ≤ 1 / 8) :
    ∀ z ∈ closedRealTube (sparseCoreLeft T q) (sparseCoreRight T + 5) ρ,
      z.re ∈ Icc (Real.log (sparseBlockScale T q : ℝ) / 2) (gaussianCoreRight T) ∧ |z.im| ≤ 1 / 4 := by
  rintro z ⟨u, hu, hzu⟩
  have hRe := (Complex.abs_re_le_norm (z - (u : ℂ))).trans hzu
  have hIm := (Complex.abs_im_le_norm (z - (u : ℂ))).trans hzu
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hRe hIm
  have hReBounds := abs_le.mp hRe
  dsimp only [sparseCoreLeft, sparseCoreRight] at hu
  exact ⟨⟨by linarith only [hu.1, hReBounds.1, hρ], by linarith only [hu.2, hReBounds.2, hρ]⟩,
    by linarith only [hIm, hρ]⟩

theorem eventually_sparse_core_window_geometry {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 4 ≤ q → q ≤ T ^ ((1 - κ) / 2) →
      2 ≤ sparseCoreLeft T q ∧ sparseCoreLeft T q ≤ sparseCoreRight T ∧
        sparseCoreRight T - sparseCoreLeft T q ≤ T := by
  have hExponent : 0 < (1 + κ) / 2 := by linarith only [hκ]
  have hGrowth := (tendsto_rpow_atTop hExponent).eventually (eventually_ge_atTop (2 : ℝ))
  have hLog : ∀ᶠ T : ℝ in atTop, Real.log T ≤ T / 8 := by
    have hRatio := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    filter_upwards [hRatio.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      eventually_gt_atTop (0 : ℝ)] with T hRatio hT
    simp only [Real.rpow_one] at hRatio
    have h := (div_le_iff₀ hT).mp hRatio
    linarith only [h]
  filter_upwards [hGrowth, hLog, eventually_ge_atTop (8 * (Real.log 2 + 20)),
    eventually_ge_atTop (1 : ℝ)] with T hGrowth hLog hLarge hT
  intro q hq hqSmall
  have hqPos : 0 < q := by linarith only [hq]
  have hLower := sparseBlockScale_log_power_lower (zero_lt_one.trans_le hT) hqPos hqSmall
  rw [show 1 - (1 - κ) / 2 = (1 + κ) / 2 by ring] at hLower
  have hUpper := sparseBlockScale_log_upper (zero_le_one.trans hT) hqPos
  have hQuot : T / q ≤ T / 4 := div_le_div_of_nonneg_left (zero_le_one.trans hT) (by norm_num) hq
  have hLogNonneg : 0 ≤ Real.log T := Real.log_nonneg hT
  have hLogTwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  dsimp only [sparseCoreLeft, sparseCoreRight, gaussianCoreRight]
  exact ⟨by linarith only [hGrowth, hLower],
    by linarith only [hUpper, hQuot, hLog, hLarge, hLogTwo],
    by linarith only [hGrowth, hLower, hLogNonneg, hT]⟩

end KacFiniteMomentLimitSet
