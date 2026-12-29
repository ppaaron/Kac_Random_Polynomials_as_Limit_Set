import KacSecondMomentLimitSet.CoreUnitWindow
import KacSecondMomentLimitSet.GeometricBlockPartition
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open Filter KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem dyadic_geometric_block_budget {b : ℕ} (hb : 1 ≤ b) :
    ((b + 2 : ℕ) : ℝ) ≤ 10 * dyadicLogScale b := by
  rw [dyadicLogScale_eq]
  push_cast
  have hbReal : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hLogBound : (3 : ℝ) ≤ 10 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hh := mul_le_mul_of_nonneg_right hLogBound (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  nlinarith only [hh, hbReal]

theorem dyadic_geometric_degree_cover (m₀ : ℕ+) {b n : ℕ}
    (hn : n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b)) :
    n + 1 ≤ growingBlockStart (geometricBlockLength m₀) (b + 2) := by
  have hnUpper : n + 1 ≤ 2 * 2 ^ b := (Finset.mem_Ico.mp hn).2
  rw [show b + 2 = (b + 1) + 1 by omega, geometricBlockStart_succ]
  apply hnUpper.trans
  calc
    _ = 2 ^ (b + 1) := by rw [pow_succ]; ring
    _ ≤ (m₀ : ℕ) * 2 ^ (b + 1) := Nat.le_mul_of_pos_left _ m₀.pos

theorem eventually_forward_core_geometry (m₀ : ℕ+) {ρ : ℝ} (hρSmall : ρ ≤ 1 / 2000) :
    ∀ᶠ b : ℕ in atTop,
      0 ≤ dyadicLogScale b ∧ ρ ≤ 3 * Real.log (dyadicLogScale b) ∧
      (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ 3 * Real.log (dyadicLogScale b) - ρ ∧
      3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ) + ρ ≤ gaussianCoreRight (dyadicLogScale b) ∧
      (secondMomentCoreCellCount (dyadicLogScale b) : ℝ) ≤ dyadicLogScale b := by
  have hLeft : Tendsto (fun b : ℕ => 3 * Real.log (dyadicLogScale b)) atTop atTop :=
    (Real.tendsto_log_atTop.comp dyadicLogScale_tendsto).const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  filter_upwards [dyadicLogScale_tendsto.eventually secondMomentCoreCellCount_geometry,
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ)),
    hLeft.eventually (eventually_ge_atTop ρ),
    hLeft.eventually (eventually_ge_atTop ((1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 + ρ))] with b hGeom hT hU hInitial
  exact ⟨hT, hU, by linarith only [hInitial], by linarith only [hGeom.2.1, hρSmall],
    hGeom.1.trans (by linarith only [hT])⟩

end KacSecondMomentLimitSet
